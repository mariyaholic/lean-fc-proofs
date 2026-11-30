// Reproduce the quantized Atris Labs step-function witness.
// Source: https://github.com/atrislabs/records/blob/1fa857a021ddbb4064708daf336758b866f75cb4/1a-sidon-autocorrelation/construction.json
// Source SHA-256: 7387452d1da74e043897ed6ea22b1453b036a8212feeaa43727aaa3f05f97abf
//
// curl -fL https://raw.githubusercontent.com/atrislabs/records/1fa857a021ddbb4064708daf336758b866f75cb4/1a-sidon-autocorrelation/construction.json -o /tmp/c1a_source.json
// sha256sum /tmp/c1a_source.json  # compare with the hash above
// g++ -std=c++17 -O2 solver/c1a_search.cpp -o /tmp/c1a_search
// /tmp/c1a_search /tmp/c1a_source.json data/c1a_witness.txt 1 1000000000
//
// The input has 65536 rational heights, each with denominator 10^13.
// For each group of `group_size` adjacent heights, sum the numerators and
// round the result to the nearest multiple of `divisor`, with ties upward.
// The output is one nonnegative integer per line. Grouping averages steps up
// to an irrelevant common scale. Verification must use exact arithmetic.
//
// Copyright (c) 2026 Atris Labs, Inc.
//
// Permission is hereby granted, free of charge, to any person obtaining a copy
// of this software and associated documentation files (the "Software"), to deal
// in the Software without restriction, including without limitation the rights
// to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
// copies of the Software, and to permit persons to whom the Software is
// furnished to do so, subject to the following conditions:
//
// The above copyright notice and this permission notice shall be included in all
// copies or substantial portions of the Software.
//
// THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
// IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
// FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
// AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
// LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
// OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
// SOFTWARE.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <iterator>
#include <regex>
#include <string>
#include <vector>

int main(int argc, char **argv) {
  if (argc != 5) {
    std::cerr << "usage: c1a_search input.json output.txt group_size divisor\n";
    return 1;
  }
  try {
    const auto group = std::stoull(argv[3]);
    const auto divisor = std::stoull(argv[4]);
    if (!group || !divisor) throw std::runtime_error("group and divisor must be positive");
    std::ifstream source(argv[1]);
    if (!source) throw std::runtime_error("cannot open source");
    const std::string json((std::istreambuf_iterator<char>(source)), {});
    const std::regex height("\\\"([0-9]+)/10000000000000\\\"");
    std::vector<std::uint64_t> values;
    for (std::sregex_iterator it(json.begin(), json.end(), height), end; it != end; ++it)
      values.push_back(std::stoull((*it)[1].str()));
    if (values.size() != 65536 || values.size() % group)
      throw std::runtime_error("expected 65536 source heights and a dividing group size");
    std::ofstream out(argv[2]);
    if (!out) throw std::runtime_error("cannot open output");
    std::uint64_t total = 0, largest = 0;
    for (std::size_t i = 0; i < values.size(); i += group) {
      unsigned __int128 block = 0;
      for (std::size_t j = 0; j < group; ++j) block += values[i + j];
      const auto q = static_cast<std::uint64_t>((block + divisor / 2) / divisor);
      out << q << '\n';
      total += q;
      largest = std::max(largest, q);
    }
    if (!out) throw std::runtime_error("could not write output");
    std::cout << "count=" << values.size() / group << " sum=" << total
              << " max=" << largest << '\n';
  } catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
  }
}

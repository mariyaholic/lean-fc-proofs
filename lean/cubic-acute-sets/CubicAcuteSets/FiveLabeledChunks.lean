module

public import CubicAcuteSets.FiveRooted

@[expose] public section

namespace CubicAcuteSets

def fiveGroup0 : List (List Nat) :=
  [[0, 3, 5, 9, 17, 30],
   [0, 3, 5, 14, 22, 25],
   [0, 3, 6, 10, 18, 29],
   [0, 3, 6, 13, 21, 26],
   [0, 3, 9, 14, 21, 26],
   [0, 3, 10, 13, 22, 25],
   [0, 3, 13, 17, 22, 26],
   [0, 3, 13, 21, 25, 30],
   [0, 3, 14, 18, 21, 25],
   [0, 3, 14, 22, 26, 29],
   [0, 5, 6, 11, 19, 28],
   [0, 5, 6, 12, 20, 27],
   [0, 5, 9, 14, 19, 28],
   [0, 5, 11, 12, 22, 25],
   [0, 5, 11, 17, 22, 28],
   [0, 5, 11, 19, 25, 30],
   [0, 5, 14, 19, 20, 25],
   [0, 5, 14, 22, 27, 28],
   [0, 6, 10, 13, 19, 28],
   [0, 6, 11, 12, 21, 26],
   [0, 6, 11, 18, 21, 28],
   [0, 6, 11, 19, 26, 29],
   [0, 6, 13, 19, 20, 26],
   [0, 6, 13, 21, 27, 28],
   [0, 7, 9, 10, 19, 28],
   [0, 7, 9, 12, 21, 26],
   [0, 7, 9, 17, 26, 28],
   [0, 7, 9, 19, 21, 30],
   [0, 7, 10, 12, 22, 25],
   [0, 7, 10, 18, 25, 28],
   [0, 7, 10, 19, 22, 29],
   [0, 7, 11, 13, 17, 30],
   [0, 7, 11, 14, 18, 29],
   [0, 7, 11, 17, 18, 28],
   [0, 7, 11, 19, 29, 30],
   [0, 7, 12, 20, 25, 26],
   [0, 7, 12, 21, 22, 27],
   [0, 7, 13, 14, 20, 27],
   [0, 7, 13, 17, 20, 26],
   [0, 7, 13, 21, 27, 30],
   [0, 7, 14, 18, 20, 25],
   [0, 7, 14, 22, 27, 29],
   [0, 9, 10, 12, 23, 24],
   [0, 9, 14, 19, 21, 24],
   [0, 9, 14, 23, 26, 28],
   [0, 10, 13, 19, 22, 24],
   [0, 10, 13, 23, 25, 28],
   [0, 11, 12, 21, 22, 24],
   [0, 11, 12, 23, 25, 26],
   [0, 11, 13, 14, 23, 24],
   [0, 11, 13, 17, 22, 24],
   [0, 11, 13, 23, 25, 30],
   [0, 11, 14, 18, 21, 24],
   [0, 11, 14, 23, 26, 29],
   [0, 13, 14, 19, 20, 24],
   [0, 13, 14, 23, 27, 28],
   [0, 15, 17, 18, 20, 24],
   [0, 15, 17, 22, 26, 28],
   [0, 15, 18, 21, 25, 28],
   [0, 15, 19, 20, 25, 26],
   [0, 15, 19, 21, 22, 24],
   [0, 15, 19, 21, 25, 30],
   [0, 15, 19, 22, 26, 29],
   [0, 15, 21, 22, 27, 28],
   [0, 15, 23, 25, 26, 28],
   [0, 15, 23, 27, 29, 30]]

def fiveGroup1 : List (List Nat) :=
  [[1, 2, 4, 8, 16, 31],
   [1, 2, 4, 15, 23, 24],
   [1, 2, 7, 11, 19, 28],
   [1, 2, 7, 12, 20, 27],
   [1, 2, 8, 15, 20, 27],
   [1, 2, 11, 12, 23, 24],
   [1, 2, 12, 16, 23, 27],
   [1, 2, 12, 20, 24, 31],
   [1, 2, 15, 19, 20, 24],
   [1, 2, 15, 23, 27, 28],
   [1, 4, 7, 10, 18, 29],
   [1, 4, 7, 13, 21, 26],
   [1, 4, 8, 15, 18, 29],
   [1, 4, 10, 13, 23, 24],
   [1, 4, 10, 16, 23, 29],
   [1, 4, 10, 18, 24, 31],
   [1, 4, 15, 18, 21, 24],
   [1, 4, 15, 23, 26, 29],
   [1, 6, 8, 11, 18, 29],
   [1, 6, 8, 13, 20, 27],
   [1, 6, 8, 16, 27, 29],
   [1, 6, 8, 18, 20, 31],
   [1, 6, 10, 12, 16, 31],
   [1, 6, 10, 15, 19, 28],
   [1, 6, 10, 16, 19, 29],
   [1, 6, 10, 18, 28, 31],
   [1, 6, 11, 13, 23, 24],
   [1, 6, 11, 18, 23, 28],
   [1, 6, 11, 19, 24, 29],
   [1, 6, 12, 15, 21, 26],
   [1, 6, 12, 16, 21, 27],
   [1, 6, 12, 20, 26, 31],
   [1, 6, 13, 20, 23, 26],
   [1, 6, 13, 21, 24, 27],
   [1, 6, 15, 19, 21, 24],
   [1, 6, 15, 23, 26, 28],
   [1, 7, 10, 13, 20, 27],
   [1, 7, 10, 18, 27, 28],
   [1, 7, 10, 19, 20, 29],
   [1, 7, 11, 12, 18, 29],
   [1, 7, 12, 18, 21, 27],
   [1, 7, 12, 20, 26, 29],
   [1, 8, 11, 13, 22, 25],
   [1, 8, 15, 18, 20, 25],
   [1, 8, 15, 22, 27, 29],
   [1, 10, 12, 15, 22, 25],
   [1, 10, 12, 16, 23, 25],
   [1, 10, 12, 22, 24, 31],
   [1, 10, 13, 20, 23, 25],
   [1, 10, 13, 22, 24, 27],
   [1, 10, 15, 19, 20, 25],
   [1, 10, 15, 22, 27, 28],
   [1, 11, 12, 18, 23, 25],
   [1, 11, 12, 22, 24, 29],
   [1, 12, 15, 18, 21, 25],
   [1, 12, 15, 22, 26, 29],
   [1, 14, 16, 19, 21, 25],
   [1, 14, 16, 23, 27, 29],
   [1, 14, 18, 20, 23, 25],
   [1, 14, 18, 20, 24, 31],
   [1, 14, 18, 21, 24, 27],
   [1, 14, 18, 23, 27, 28],
   [1, 14, 19, 20, 24, 29],
   [1, 14, 20, 23, 26, 29],
   [1, 14, 22, 24, 27, 29],
   [1, 14, 22, 26, 28, 31]]

def fiveGroup2 : List (List Nat) :=
  [[2, 4, 7, 9, 17, 30],
   [2, 4, 7, 14, 22, 25],
   [2, 4, 8, 15, 17, 30],
   [2, 4, 9, 14, 23, 24],
   [2, 4, 9, 16, 23, 30],
   [2, 4, 9, 17, 24, 31],
   [2, 4, 15, 17, 22, 24],
   [2, 4, 15, 23, 25, 30],
   [2, 5, 8, 11, 17, 30],
   [2, 5, 8, 14, 20, 27],
   [2, 5, 8, 16, 27, 30],
   [2, 5, 8, 17, 20, 31],
   [2, 5, 9, 12, 16, 31],
   [2, 5, 9, 15, 19, 28],
   [2, 5, 9, 16, 19, 30],
   [2, 5, 9, 17, 28, 31],
   [2, 5, 11, 14, 23, 24],
   [2, 5, 11, 17, 23, 28],
   [2, 5, 11, 19, 24, 30],
   [2, 5, 12, 15, 22, 25],
   [2, 5, 12, 16, 22, 27],
   [2, 5, 12, 20, 25, 31],
   [2, 5, 14, 20, 23, 25],
   [2, 5, 14, 22, 24, 27],
   [2, 5, 15, 19, 22, 24],
   [2, 5, 15, 23, 25, 28],
   [2, 7, 9, 14, 20, 27],
   [2, 7, 9, 17, 27, 28],
   [2, 7, 9, 19, 20, 30],
   [2, 7, 11, 12, 17, 30],
   [2, 7, 12, 17, 22, 27],
   [2, 7, 12, 20, 25, 30],
   [2, 8, 11, 14, 21, 26],
   [2, 8, 15, 17, 20, 26],
   [2, 8, 15, 21, 27, 30],
   [2, 9, 12, 15, 21, 26],
   [2, 9, 12, 16, 23, 26],
   [2, 9, 12, 21, 24, 31],
   [2, 9, 14, 20, 23, 26],
   [2, 9, 14, 21, 24, 27],
   [2, 9, 15, 19, 20, 26],
   [2, 9, 15, 21, 27, 28],
   [2, 11, 12, 17, 23, 26],
   [2, 11, 12, 21, 24, 30],
   [2, 12, 15, 17, 22, 26],
   [2, 12, 15, 21, 25, 30],
   [2, 13, 16, 19, 22, 26],
   [2, 13, 16, 23, 27, 30],
   [2, 13, 17, 20, 23, 26],
   [2, 13, 17, 20, 24, 31],
   [2, 13, 17, 22, 24, 27],
   [2, 13, 17, 23, 27, 28],
   [2, 13, 19, 20, 24, 30],
   [2, 13, 20, 23, 25, 30],
   [2, 13, 21, 24, 27, 30],
   [2, 13, 21, 25, 28, 31]]

def fiveGroup3 : List (List Nat) :=
  [[3, 4, 8, 13, 17, 30],
   [3, 4, 8, 14, 18, 29],
   [3, 4, 8, 16, 29, 30],
   [3, 4, 8, 17, 18, 31],
   [3, 4, 9, 10, 16, 31],
   [3, 4, 9, 15, 21, 26],
   [3, 4, 9, 16, 21, 30],
   [3, 4, 9, 17, 26, 31],
   [3, 4, 10, 15, 22, 25],
   [3, 4, 10, 16, 22, 29],
   [3, 4, 10, 18, 25, 31],
   [3, 4, 13, 14, 23, 24],
   [3, 4, 13, 17, 23, 26],
   [3, 4, 13, 21, 24, 30],
   [3, 4, 14, 18, 23, 25],
   [3, 4, 14, 22, 24, 29],
   [3, 4, 15, 21, 22, 24],
   [3, 4, 15, 23, 25, 26],
   [3, 5, 6, 8, 16, 31],
   [3, 5, 6, 15, 23, 24],
   [3, 5, 8, 15, 22, 25],
   [3, 5, 8, 16, 25, 30],
   [3, 5, 8, 17, 22, 31],
   [3, 5, 9, 14, 16, 31],
   [3, 5, 14, 16, 23, 25],
   [3, 5, 14, 22, 24, 31],
   [3, 6, 8, 15, 21, 26],
   [3, 6, 8, 16, 26, 29],
   [3, 6, 8, 18, 21, 31],
   [3, 6, 10, 13, 16, 31],
   [3, 6, 13, 16, 23, 26],
   [3, 6, 13, 21, 24, 31],
   [3, 8, 13, 14, 20, 27],
   [3, 8, 13, 17, 22, 27],
   [3, 8, 13, 20, 25, 30],
   [3, 8, 14, 18, 21, 27],
   [3, 8, 14, 20, 26, 29],
   [3, 8, 15, 20, 25, 26],
   [3, 8, 15, 21, 22, 27],
   [3, 9, 10, 15, 20, 27],
   [3, 9, 14, 16, 21, 27],
   [3, 9, 14, 20, 26, 31],
   [3, 10, 13, 16, 22, 27],
   [3, 10, 13, 20, 25, 31],
   [3, 12, 16, 21, 22, 27],
   [3, 12, 16, 21, 25, 30],
   [3, 12, 16, 22, 26, 29],
   [3, 12, 16, 23, 25, 26],
   [3, 12, 17, 18, 23, 27],
   [3, 12, 17, 22, 26, 31],
   [3, 12, 18, 21, 25, 31],
   [3, 12, 20, 24, 29, 30],
   [3, 12, 20, 25, 26, 31],
   [3, 12, 21, 22, 24, 31],
   [3, 13, 14, 16, 23, 27],
   [3, 13, 14, 20, 24, 31]]

def fiveGroup4 : List (List Nat) :=
  [[4, 7, 9, 14, 18, 29],
   [4, 7, 9, 17, 26, 29],
   [4, 7, 9, 18, 21, 30],
   [4, 7, 10, 13, 17, 30],
   [4, 7, 10, 17, 22, 29],
   [4, 7, 10, 18, 25, 30],
   [4, 8, 13, 14, 19, 28],
   [4, 8, 15, 17, 18, 28],
   [4, 8, 15, 19, 29, 30],
   [4, 9, 10, 15, 19, 28],
   [4, 9, 10, 16, 23, 28],
   [4, 9, 10, 19, 24, 31],
   [4, 9, 14, 18, 23, 28],
   [4, 9, 14, 19, 24, 29],
   [4, 9, 15, 18, 21, 28],
   [4, 9, 15, 19, 26, 29],
   [4, 10, 13, 17, 23, 28],
   [4, 10, 13, 19, 24, 30],
   [4, 10, 15, 17, 22, 28],
   [4, 10, 15, 19, 25, 30],
   [4, 11, 16, 21, 22, 28],
   [4, 11, 16, 23, 29, 30],
   [4, 11, 17, 18, 23, 28],
   [4, 11, 17, 18, 24, 31],
   [4, 11, 17, 22, 24, 29],
   [4, 11, 17, 23, 26, 29],
   [4, 11, 18, 21, 24, 30],
   [4, 11, 18, 23, 25, 30],
   [4, 11, 19, 24, 29, 30],
   [4, 11, 19, 25, 26, 31]]

def fiveGroup5 : List (List Nat) :=
  [[5, 6, 8, 15, 19, 28],
   [5, 6, 8, 16, 27, 28],
   [5, 6, 8, 19, 20, 31],
   [5, 6, 11, 12, 16, 31],
   [5, 6, 11, 16, 23, 28],
   [5, 6, 11, 19, 24, 31],
   [5, 8, 11, 14, 18, 29],
   [5, 8, 11, 17, 22, 29],
   [5, 8, 11, 18, 25, 30],
   [5, 8, 14, 18, 27, 28],
   [5, 8, 14, 19, 20, 29],
   [5, 8, 15, 18, 25, 28],
   [5, 8, 15, 19, 22, 29],
   [5, 9, 12, 15, 18, 29],
   [5, 9, 14, 16, 19, 29],
   [5, 9, 14, 18, 28, 31],
   [5, 10, 16, 19, 22, 29],
   [5, 10, 16, 19, 25, 30],
   [5, 10, 16, 22, 27, 28],
   [5, 10, 16, 23, 25, 28],
   [5, 10, 17, 20, 23, 29],
   [5, 10, 17, 22, 28, 31],
   [5, 10, 18, 24, 27, 30],
   [5, 10, 18, 25, 28, 31],
   [5, 10, 19, 20, 25, 31],
   [5, 10, 19, 22, 24, 31],
   [5, 11, 12, 16, 22, 29],
   [5, 11, 12, 18, 25, 31],
   [5, 11, 14, 16, 23, 29],
   [5, 11, 14, 18, 24, 31]]

def fiveGroup6 : List (List Nat) :=
  [[6, 8, 11, 13, 17, 30],
   [6, 8, 11, 17, 26, 29],
   [6, 8, 11, 18, 21, 30],
   [6, 8, 13, 17, 27, 28],
   [6, 8, 13, 19, 20, 30],
   [6, 8, 15, 17, 26, 28],
   [6, 8, 15, 19, 21, 30],
   [6, 9, 16, 19, 21, 30],
   [6, 9, 16, 19, 26, 29],
   [6, 9, 16, 21, 27, 28],
   [6, 9, 16, 23, 26, 28],
   [6, 9, 17, 24, 27, 29],
   [6, 9, 17, 26, 28, 31],
   [6, 9, 18, 20, 23, 30],
   [6, 9, 18, 21, 28, 31],
   [6, 9, 19, 20, 26, 31],
   [6, 9, 19, 21, 24, 31],
   [6, 10, 12, 15, 17, 30],
   [6, 10, 13, 16, 19, 30],
   [6, 10, 13, 17, 28, 31],
   [6, 11, 12, 16, 21, 30],
   [6, 11, 12, 17, 26, 31],
   [6, 11, 13, 16, 23, 30],
   [6, 11, 13, 17, 24, 31]]

def fiveGroup7 : List (List Nat) :=
  [[7, 8, 16, 25, 26, 28],
   [7, 8, 16, 27, 29, 30],
   [7, 8, 17, 18, 20, 31],
   [7, 8, 17, 18, 27, 28],
   [7, 8, 17, 20, 26, 29],
   [7, 8, 17, 22, 27, 29],
   [7, 8, 18, 20, 25, 30],
   [7, 8, 18, 21, 27, 30],
   [7, 8, 19, 20, 29, 30],
   [7, 8, 19, 21, 22, 31],
   [7, 9, 10, 12, 16, 31],
   [7, 9, 10, 16, 27, 28],
   [7, 9, 10, 19, 20, 31],
   [7, 9, 12, 16, 26, 29],
   [7, 9, 12, 18, 21, 31],
   [7, 9, 14, 16, 27, 29],
   [7, 9, 14, 18, 20, 31],
   [7, 10, 12, 16, 25, 30],
   [7, 10, 12, 17, 22, 31],
   [7, 10, 13, 16, 27, 30],
   [7, 10, 13, 17, 20, 31],
   [7, 11, 12, 16, 29, 30],
   [7, 11, 12, 17, 18, 31],
   [7, 11, 13, 14, 16, 31]]

def fiveLabeled : List (List Nat) :=
  fiveGroup0 ++ (fiveGroup1 ++ (fiveGroup2 ++ (fiveGroup3 ++ (fiveGroup4 ++ (fiveGroup5 ++ (fiveGroup6 ++ (fiveGroup7)))))))

theorem fiveGroup0_count : fiveGroup0.length = 66 := by decide
theorem fiveGroup0_nodup : fiveGroup0.Nodup := by decide
theorem fiveGroup0_valid : fiveGroup0.all (fun xs => isAcuteMaskB 5 xs && decide (xs.length = 6)) = true := by decide
theorem fiveGroup0_head : fiveGroup0.all (fun xs => decide (xs.head? = some 0)) = true := by decide

theorem fiveGroup1_count : fiveGroup1.length = 66 := by decide
theorem fiveGroup1_nodup : fiveGroup1.Nodup := by decide
theorem fiveGroup1_valid : fiveGroup1.all (fun xs => isAcuteMaskB 5 xs && decide (xs.length = 6)) = true := by decide
theorem fiveGroup1_head : fiveGroup1.all (fun xs => decide (xs.head? = some 1)) = true := by decide

theorem fiveGroup2_count : fiveGroup2.length = 56 := by decide
theorem fiveGroup2_nodup : fiveGroup2.Nodup := by decide
theorem fiveGroup2_valid : fiveGroup2.all (fun xs => isAcuteMaskB 5 xs && decide (xs.length = 6)) = true := by decide
theorem fiveGroup2_head : fiveGroup2.all (fun xs => decide (xs.head? = some 2)) = true := by decide

theorem fiveGroup3_count : fiveGroup3.length = 56 := by decide
theorem fiveGroup3_nodup : fiveGroup3.Nodup := by decide
theorem fiveGroup3_valid : fiveGroup3.all (fun xs => isAcuteMaskB 5 xs && decide (xs.length = 6)) = true := by decide
theorem fiveGroup3_head : fiveGroup3.all (fun xs => decide (xs.head? = some 3)) = true := by decide

theorem fiveGroup4_count : fiveGroup4.length = 30 := by decide
theorem fiveGroup4_nodup : fiveGroup4.Nodup := by decide
theorem fiveGroup4_valid : fiveGroup4.all (fun xs => isAcuteMaskB 5 xs && decide (xs.length = 6)) = true := by decide
theorem fiveGroup4_head : fiveGroup4.all (fun xs => decide (xs.head? = some 4)) = true := by decide

theorem fiveGroup5_count : fiveGroup5.length = 30 := by decide
theorem fiveGroup5_nodup : fiveGroup5.Nodup := by decide
theorem fiveGroup5_valid : fiveGroup5.all (fun xs => isAcuteMaskB 5 xs && decide (xs.length = 6)) = true := by decide
theorem fiveGroup5_head : fiveGroup5.all (fun xs => decide (xs.head? = some 5)) = true := by decide

theorem fiveGroup6_count : fiveGroup6.length = 24 := by decide
theorem fiveGroup6_nodup : fiveGroup6.Nodup := by decide
theorem fiveGroup6_valid : fiveGroup6.all (fun xs => isAcuteMaskB 5 xs && decide (xs.length = 6)) = true := by decide
theorem fiveGroup6_head : fiveGroup6.all (fun xs => decide (xs.head? = some 6)) = true := by decide

theorem fiveGroup7_count : fiveGroup7.length = 24 := by decide
theorem fiveGroup7_nodup : fiveGroup7.Nodup := by decide
theorem fiveGroup7_valid : fiveGroup7.all (fun xs => isAcuteMaskB 5 xs && decide (xs.length = 6)) = true := by decide
theorem fiveGroup7_head : fiveGroup7.all (fun xs => decide (xs.head? = some 7)) = true := by decide


theorem fiveGroup1_not_head0 : fiveGroup1.all (fun xs => decide (xs.head? ≠ some 0)) = true := by decide
theorem fiveGroup2_not_head0 : fiveGroup2.all (fun xs => decide (xs.head? ≠ some 0)) = true := by decide
theorem fiveGroup3_not_head0 : fiveGroup3.all (fun xs => decide (xs.head? ≠ some 0)) = true := by decide
theorem fiveGroup4_not_head0 : fiveGroup4.all (fun xs => decide (xs.head? ≠ some 0)) = true := by decide
theorem fiveGroup5_not_head0 : fiveGroup5.all (fun xs => decide (xs.head? ≠ some 0)) = true := by decide
theorem fiveGroup6_not_head0 : fiveGroup6.all (fun xs => decide (xs.head? ≠ some 0)) = true := by decide
theorem fiveGroup7_not_head0 : fiveGroup7.all (fun xs => decide (xs.head? ≠ some 0)) = true := by decide
theorem fiveGroup2_not_head1 : fiveGroup2.all (fun xs => decide (xs.head? ≠ some 1)) = true := by decide
theorem fiveGroup3_not_head1 : fiveGroup3.all (fun xs => decide (xs.head? ≠ some 1)) = true := by decide
theorem fiveGroup4_not_head1 : fiveGroup4.all (fun xs => decide (xs.head? ≠ some 1)) = true := by decide
theorem fiveGroup5_not_head1 : fiveGroup5.all (fun xs => decide (xs.head? ≠ some 1)) = true := by decide
theorem fiveGroup6_not_head1 : fiveGroup6.all (fun xs => decide (xs.head? ≠ some 1)) = true := by decide
theorem fiveGroup7_not_head1 : fiveGroup7.all (fun xs => decide (xs.head? ≠ some 1)) = true := by decide
theorem fiveGroup3_not_head2 : fiveGroup3.all (fun xs => decide (xs.head? ≠ some 2)) = true := by decide
theorem fiveGroup4_not_head2 : fiveGroup4.all (fun xs => decide (xs.head? ≠ some 2)) = true := by decide
theorem fiveGroup5_not_head2 : fiveGroup5.all (fun xs => decide (xs.head? ≠ some 2)) = true := by decide
theorem fiveGroup6_not_head2 : fiveGroup6.all (fun xs => decide (xs.head? ≠ some 2)) = true := by decide
theorem fiveGroup7_not_head2 : fiveGroup7.all (fun xs => decide (xs.head? ≠ some 2)) = true := by decide
theorem fiveGroup4_not_head3 : fiveGroup4.all (fun xs => decide (xs.head? ≠ some 3)) = true := by decide
theorem fiveGroup5_not_head3 : fiveGroup5.all (fun xs => decide (xs.head? ≠ some 3)) = true := by decide
theorem fiveGroup6_not_head3 : fiveGroup6.all (fun xs => decide (xs.head? ≠ some 3)) = true := by decide
theorem fiveGroup7_not_head3 : fiveGroup7.all (fun xs => decide (xs.head? ≠ some 3)) = true := by decide
theorem fiveGroup5_not_head4 : fiveGroup5.all (fun xs => decide (xs.head? ≠ some 4)) = true := by decide
theorem fiveGroup6_not_head4 : fiveGroup6.all (fun xs => decide (xs.head? ≠ some 4)) = true := by decide
theorem fiveGroup7_not_head4 : fiveGroup7.all (fun xs => decide (xs.head? ≠ some 4)) = true := by decide
theorem fiveGroup6_not_head5 : fiveGroup6.all (fun xs => decide (xs.head? ≠ some 5)) = true := by decide
theorem fiveGroup7_not_head5 : fiveGroup7.all (fun xs => decide (xs.head? ≠ some 5)) = true := by decide
theorem fiveGroup7_not_head6 : fiveGroup7.all (fun xs => decide (xs.head? ≠ some 6)) = true := by decide

theorem disjoint_by_heads (A B : List (List Nat)) (head : Nat)
    (ha : A.all (fun xs => decide (xs.head? = some head)) = true)
    (hb : B.all (fun xs => decide (xs.head? ≠ some head)) = true) :
    ∀ a ∈ A, ∀ b ∈ B, a ≠ b := by
  intro a ha' b hb' heq
  subst b
  have h1 := (List.all_eq_true.mp ha) a ha'
  have h2 := (List.all_eq_true.mp hb) a hb'
  simp only [decide_eq_true_eq] at h1 h2
  exact h2 h1

theorem fiveRest0_not_head : (fiveGroup1 ++ (fiveGroup2 ++ (fiveGroup3 ++ (fiveGroup4 ++ (fiveGroup5 ++ (fiveGroup6 ++ (fiveGroup7))))))).all (fun xs => decide (xs.head? ≠ some 0)) = true := by
  simp only [List.all_append, Bool.and_eq_true, fiveGroup1_not_head0, fiveGroup2_not_head0, fiveGroup3_not_head0, fiveGroup4_not_head0, fiveGroup5_not_head0, fiveGroup6_not_head0, fiveGroup7_not_head0, true_and]

theorem fiveGroup0_disjoint : ∀ a ∈ fiveGroup0, ∀ b ∈ (fiveGroup1 ++ (fiveGroup2 ++ (fiveGroup3 ++ (fiveGroup4 ++ (fiveGroup5 ++ (fiveGroup6 ++ (fiveGroup7))))))), a ≠ b :=
  disjoint_by_heads _ _ 0 fiveGroup0_head fiveRest0_not_head

theorem fiveRest1_not_head : (fiveGroup2 ++ (fiveGroup3 ++ (fiveGroup4 ++ (fiveGroup5 ++ (fiveGroup6 ++ (fiveGroup7)))))).all (fun xs => decide (xs.head? ≠ some 1)) = true := by
  simp only [List.all_append, Bool.and_eq_true, fiveGroup2_not_head1, fiveGroup3_not_head1, fiveGroup4_not_head1, fiveGroup5_not_head1, fiveGroup6_not_head1, fiveGroup7_not_head1, true_and]

theorem fiveGroup1_disjoint : ∀ a ∈ fiveGroup1, ∀ b ∈ (fiveGroup2 ++ (fiveGroup3 ++ (fiveGroup4 ++ (fiveGroup5 ++ (fiveGroup6 ++ (fiveGroup7)))))), a ≠ b :=
  disjoint_by_heads _ _ 1 fiveGroup1_head fiveRest1_not_head

theorem fiveRest2_not_head : (fiveGroup3 ++ (fiveGroup4 ++ (fiveGroup5 ++ (fiveGroup6 ++ (fiveGroup7))))).all (fun xs => decide (xs.head? ≠ some 2)) = true := by
  simp only [List.all_append, Bool.and_eq_true, fiveGroup3_not_head2, fiveGroup4_not_head2, fiveGroup5_not_head2, fiveGroup6_not_head2, fiveGroup7_not_head2, true_and]

theorem fiveGroup2_disjoint : ∀ a ∈ fiveGroup2, ∀ b ∈ (fiveGroup3 ++ (fiveGroup4 ++ (fiveGroup5 ++ (fiveGroup6 ++ (fiveGroup7))))), a ≠ b :=
  disjoint_by_heads _ _ 2 fiveGroup2_head fiveRest2_not_head

theorem fiveRest3_not_head : (fiveGroup4 ++ (fiveGroup5 ++ (fiveGroup6 ++ (fiveGroup7)))).all (fun xs => decide (xs.head? ≠ some 3)) = true := by
  simp only [List.all_append, Bool.and_eq_true, fiveGroup4_not_head3, fiveGroup5_not_head3, fiveGroup6_not_head3, fiveGroup7_not_head3, true_and]

theorem fiveGroup3_disjoint : ∀ a ∈ fiveGroup3, ∀ b ∈ (fiveGroup4 ++ (fiveGroup5 ++ (fiveGroup6 ++ (fiveGroup7)))), a ≠ b :=
  disjoint_by_heads _ _ 3 fiveGroup3_head fiveRest3_not_head

theorem fiveRest4_not_head : (fiveGroup5 ++ (fiveGroup6 ++ (fiveGroup7))).all (fun xs => decide (xs.head? ≠ some 4)) = true := by
  simp only [List.all_append, Bool.and_eq_true, fiveGroup5_not_head4, fiveGroup6_not_head4, fiveGroup7_not_head4, true_and]

theorem fiveGroup4_disjoint : ∀ a ∈ fiveGroup4, ∀ b ∈ (fiveGroup5 ++ (fiveGroup6 ++ (fiveGroup7))), a ≠ b :=
  disjoint_by_heads _ _ 4 fiveGroup4_head fiveRest4_not_head

theorem fiveRest5_not_head : (fiveGroup6 ++ (fiveGroup7)).all (fun xs => decide (xs.head? ≠ some 5)) = true := by
  simp only [List.all_append, Bool.and_eq_true, fiveGroup6_not_head5, fiveGroup7_not_head5, true_and]

theorem fiveGroup5_disjoint : ∀ a ∈ fiveGroup5, ∀ b ∈ (fiveGroup6 ++ (fiveGroup7)), a ≠ b :=
  disjoint_by_heads _ _ 5 fiveGroup5_head fiveRest5_not_head

theorem fiveRest6_not_head : (fiveGroup7).all (fun xs => decide (xs.head? ≠ some 6)) = true := by
  exact fiveGroup7_not_head6

theorem fiveGroup6_disjoint : ∀ a ∈ fiveGroup6, ∀ b ∈ (fiveGroup7), a ≠ b :=
  disjoint_by_heads _ _ 6 fiveGroup6_head fiveRest6_not_head

theorem fiveLabeled_nodup : fiveLabeled.Nodup := by
  unfold fiveLabeled
  exact List.nodup_append.mpr ⟨fiveGroup0_nodup, List.nodup_append.mpr ⟨fiveGroup1_nodup, List.nodup_append.mpr ⟨fiveGroup2_nodup, List.nodup_append.mpr ⟨fiveGroup3_nodup, List.nodup_append.mpr ⟨fiveGroup4_nodup, List.nodup_append.mpr ⟨fiveGroup5_nodup, List.nodup_append.mpr ⟨fiveGroup6_nodup, fiveGroup7_nodup, fiveGroup6_disjoint⟩, fiveGroup5_disjoint⟩, fiveGroup4_disjoint⟩, fiveGroup3_disjoint⟩, fiveGroup2_disjoint⟩, fiveGroup1_disjoint⟩, fiveGroup0_disjoint⟩

theorem fiveLabeled_count : fiveLabeled.length = 352 := by
  simp only [fiveLabeled, List.length_append, fiveGroup0_count, fiveGroup1_count, fiveGroup2_count, fiveGroup3_count, fiveGroup4_count, fiveGroup5_count, fiveGroup6_count, fiveGroup7_count]

theorem fiveLabeled_valid_check :
    fiveLabeled.all (fun xs => isAcuteMaskB 5 xs && decide (xs.length = 6)) = true := by
  simp only [fiveLabeled, List.all_append, Bool.and_eq_true, fiveGroup0_valid, fiveGroup1_valid, fiveGroup2_valid, fiveGroup3_valid, fiveGroup4_valid, fiveGroup5_valid, fiveGroup6_valid, fiveGroup7_valid, true_and]

end CubicAcuteSets

end

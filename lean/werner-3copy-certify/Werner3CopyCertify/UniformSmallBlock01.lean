module

public import Werner3CopyCertify.UniformCert

@[expose] public section

namespace Werner3CopyCertify.UniformBlock196
open UniformCert

-- Source tau = [0, 1], block indices = [1, 1, 1]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((11804524532382326145089 : Rat) / 1470585895157182048665337856)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((11804524532382326145089 : Rat) / 1470585895157182048665337856), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock196

namespace Werner3CopyCertify.UniformBlock197
open UniformCert

-- Source tau = [0, 1], block indices = [1, 1, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((1769257586999372112611 : Rat) / 1470585895157182048665337856)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((1769257586999372112611 : Rat) / 1470585895157182048665337856), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock197

namespace Werner3CopyCertify.UniformBlock198
open UniformCert

-- Source tau = [0, 1], block indices = [1, 1, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((27071241121767002796365 : Rat) / 1470585895157182048665337856)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((27071241121767002796365 : Rat) / 1470585895157182048665337856), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock198

namespace Werner3CopyCertify.UniformBlock200
open UniformCert

-- Source tau = [0, 1], block indices = [1, 1, 5]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((97634769479508757003939 : Rat) / 47058748645029825557290811392), ((-229430232183 : Rat) / 144115188075855872)],
    [((-229430232183 : Rat) / 144115188075855872), ((132552953658462570219009 : Rat) / 47058748645029825557290811392)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((97634769479508757003939 : Rat) / 47058748645029825557290811392), [((1 : Rat) / 1), ((-149834306460297904764051 : Rat) / 195269538959017514007878)]⟩,
    ⟨((29316788904649529498771843343108265421640775203 : Rat) / 18378280303806528341341739711586440755878113000292352), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock200

namespace Werner3CopyCertify.UniformBlock201
open UniformCert

-- Source tau = [0, 1], block indices = [1, 2, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((1769257586999372112611 : Rat) / 1470585895157182048665337856)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((1769257586999372112611 : Rat) / 1470585895157182048665337856), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock201

namespace Werner3CopyCertify.UniformBlock202
open UniformCert

-- Source tau = [0, 1], block indices = [1, 2, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((7186937321321281124967 : Rat) / 1470585895157182048665337856)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((7186937321321281124967 : Rat) / 1470585895157182048665337856), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock202

namespace Werner3CopyCertify.UniformBlock204
open UniformCert

-- Source tau = [0, 1], block indices = [1, 2, 5]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((45846692439922135469451 : Rat) / 47058748645029825557290811392), ((-118125902481 : Rat) / 144115188075855872)],
    [((-118125902481 : Rat) / 144115188075855872), ((74443562705189681951455 : Rat) / 47058748645029825557290811392)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((45846692439922135469451 : Rat) / 47058748645029825557290811392), [((1 : Rat) / 1), ((-25714880009245322518919 : Rat) / 30564461626614756979634)]⟩,
    ⟨((2566889669632864814568228821482242828284549257 : Rat) / 2876650634315046586107326389757267286862254158381056), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock204

namespace Werner3CopyCertify.UniformBlock205
open UniformCert

-- Source tau = [0, 1], block indices = [1, 3, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((111732499666874093569633 : Rat) / 367646473789295512166334464)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((111732499666874093569633 : Rat) / 367646473789295512166334464), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock205

namespace Werner3CopyCertify.UniformBlock207
open UniformCert

-- Source tau = [0, 1], block indices = [1, 3, 5]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((989893144868161072713615 : Rat) / 23529374322514912778645405696), ((-2827538282559 : Rat) / 72057594037927936)],
    [((-2827538282559 : Rat) / 72057594037927936), ((1862289025440663025967535 : Rat) / 47058748645029825557290811392)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((989893144868161072713615 : Rat) / 23529374322514912778645405696), [((1 : Rat) / 1), ((-615528060572890136672041 : Rat) / 659928763245440715142410)]⟩,
    ⟨((30784571102247767778247836692885243345062780769 : Rat) / 10351807264397530599757249589611431921532136576778240), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock207

namespace Werner3CopyCertify.UniformBlock211
open UniformCert

-- Source tau = [0, 1], block indices = [2, 2, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((11804524532382326145089 : Rat) / 1470585895157182048665337856)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((11804524532382326145089 : Rat) / 1470585895157182048665337856), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock211

namespace Werner3CopyCertify.UniformBlock212
open UniformCert

-- Source tau = [0, 1], block indices = [2, 2, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((27071241121767002796365 : Rat) / 1470585895157182048665337856)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((27071241121767002796365 : Rat) / 1470585895157182048665337856), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock212

namespace Werner3CopyCertify.UniformBlock214
open UniformCert

-- Source tau = [0, 1], block indices = [2, 2, 5]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((97634769479508757003939 : Rat) / 47058748645029825557290811392), ((-229430232183 : Rat) / 144115188075855872)],
    [((-229430232183 : Rat) / 144115188075855872), ((132552953658462570219009 : Rat) / 47058748645029825557290811392)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((97634769479508757003939 : Rat) / 47058748645029825557290811392), [((1 : Rat) / 1), ((-149834306460297904764051 : Rat) / 195269538959017514007878)]⟩,
    ⟨((29316788904649529498771843343108265421640775203 : Rat) / 18378280303806528341341739711586440755878113000292352), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock214

namespace Werner3CopyCertify.UniformBlock215
open UniformCert

-- Source tau = [0, 1], block indices = [2, 3, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((111732499666874093569633 : Rat) / 367646473789295512166334464)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((111732499666874093569633 : Rat) / 367646473789295512166334464), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock215

namespace Werner3CopyCertify.UniformBlock217
open UniformCert

-- Source tau = [0, 1], block indices = [2, 3, 5]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((989893144868161072713615 : Rat) / 23529374322514912778645405696), ((-2827538282559 : Rat) / 72057594037927936)],
    [((-2827538282559 : Rat) / 72057594037927936), ((1862289025440663025967535 : Rat) / 47058748645029825557290811392)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((989893144868161072713615 : Rat) / 23529374322514912778645405696), [((1 : Rat) / 1), ((-615528060572890136672041 : Rat) / 659928763245440715142410)]⟩,
    ⟨((30784571102247767778247836692885243345062780769 : Rat) / 10351807264397530599757249589611431921532136576778240), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock217

namespace Werner3CopyCertify.UniformBlock221
open UniformCert

-- Source tau = [0, 1], block indices = [3, 3, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((94470865710650096452199889005 : Rat) / 367646473789295512166334464)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((94470865710650096452199889005 : Rat) / 367646473789295512166334464), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock221

namespace Werner3CopyCertify.UniformBlock223
open UniformCert

-- Source tau = [0, 1], block indices = [3, 3, 5]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((666811147572980030194343 : Rat) / 1470585895157182048665337856), ((-13005148127797 : Rat) / 36028797018963968)],
    [((-13005148127797 : Rat) / 36028797018963968), ((115673568971157925988209 : Rat) / 367646473789295512166334464)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((666811147572980030194343 : Rat) / 1470585895157182048665337856), [((1 : Rat) / 1), ((-1213327051602730669370287 : Rat) / 1524139765881097211872784)]⟩,
    ⟨((978234186084393732747453165088264390682859010201 : Rat) / 35862055071246579484119071249705684391306365620977664), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock223

namespace Werner3CopyCertify.UniformBlock231
open UniformCert

-- Source tau = [0, 2], block indices = [0, 0, 0]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((141249613806876602259121 : Rat) / 376469989160238604458326491136)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((141249613806876602259121 : Rat) / 376469989160238604458326491136), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock231

namespace Werner3CopyCertify.UniformBlock232
open UniformCert

-- Source tau = [0, 2], block indices = [0, 0, 1]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((8873307643102210219999 : Rat) / 23529374322514912778645405696)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((8873307643102210219999 : Rat) / 23529374322514912778645405696), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock232

namespace Werner3CopyCertify.UniformBlock233
open UniformCert

-- Source tau = [0, 2], block indices = [0, 0, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((8873307643102210219999 : Rat) / 23529374322514912778645405696)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((8873307643102210219999 : Rat) / 23529374322514912778645405696), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock233

namespace Werner3CopyCertify.UniformBlock234
open UniformCert

-- Source tau = [0, 2], block indices = [0, 0, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((36342679830536130977437 : Rat) / 94117497290059651114581622784)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((36342679830536130977437 : Rat) / 94117497290059651114581622784), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock234

namespace Werner3CopyCertify.UniformBlock236
open UniformCert

-- Source tau = [0, 2], block indices = [0, 0, 5]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((140653286516733415380029 : Rat) / 376469989160238604458326491136), ((-498452695 : Rat) / 576460752303423488)],
    [((-498452695 : Rat) / 576460752303423488), ((283817236907287707404121 : Rat) / 752939978320477208916652982272)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((140653286516733415380029 : Rat) / 376469989160238604458326491136), [((1 : Rat) / 1), ((-325525163567024140915 : Rat) / 140653286516733415380029)]⟩,
    ⟨((39919615207844112888979516556568528772741625059 : Rat) / 105903482500613127095940921692579724918731735079845888), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock236

namespace Werner3CopyCertify.UniformBlock237
open UniformCert

-- Source tau = [0, 2], block indices = [0, 1, 1]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((39629540558661182391365 : Rat) / 94117497290059651114581622784)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((39629540558661182391365 : Rat) / 94117497290059651114581622784), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock237

namespace Werner3CopyCertify.UniformBlock238
open UniformCert

-- Source tau = [0, 2], block indices = [0, 1, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((36694458199615071911355 : Rat) / 94117497290059651114581622784)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((36694458199615071911355 : Rat) / 94117497290059651114581622784), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock238

namespace Werner3CopyCertify.UniformBlock239
open UniformCert

-- Source tau = [0, 2], block indices = [0, 1, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((11050226465859140557071 : Rat) / 23529374322514912778645405696)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((11050226465859140557071 : Rat) / 23529374322514912778645405696), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock239

namespace Werner3CopyCertify.UniformBlock241
open UniformCert

-- Source tau = [0, 2], block indices = [0, 1, 5]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((71468257366717046081039 : Rat) / 188234994580119302229163245568), ((-1332215227 : Rat) / 144115188075855872)],
    [((-1332215227 : Rat) / 144115188075855872), ((148565670666211319736477 : Rat) / 376469989160238604458326491136)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((71468257366717046081039 : Rat) / 188234994580119302229163245568), [((1 : Rat) / 1), ((-1740063135482315711438 : Rat) / 71468257366717046081039)]⟩,
    ⟨((10611673947600786615391107577786923138898303915 : Rat) / 26905654076149109127752496592092367151637424771170304), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock241

namespace Werner3CopyCertify.UniformBlock242
open UniformCert

-- Source tau = [0, 2], block indices = [0, 2, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((39629540558661182391365 : Rat) / 94117497290059651114581622784)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((39629540558661182391365 : Rat) / 94117497290059651114581622784), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock242

namespace Werner3CopyCertify.UniformBlock243
open UniformCert

-- Source tau = [0, 2], block indices = [0, 2, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((11050226465859140557071 : Rat) / 23529374322514912778645405696)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((11050226465859140557071 : Rat) / 23529374322514912778645405696), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock243

namespace Werner3CopyCertify.UniformBlock245
open UniformCert

-- Source tau = [0, 2], block indices = [0, 2, 5]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((71468257366717046081039 : Rat) / 188234994580119302229163245568), ((-1332215227 : Rat) / 144115188075855872)],
    [((-1332215227 : Rat) / 144115188075855872), ((148565670666211319736477 : Rat) / 376469989160238604458326491136)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((71468257366717046081039 : Rat) / 188234994580119302229163245568), [((1 : Rat) / 1), ((-1740063135482315711438 : Rat) / 71468257366717046081039)]⟩,
    ⟨((10611673947600786615391107577786923138898303915 : Rat) / 26905654076149109127752496592092367151637424771170304), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock245

namespace Werner3CopyCertify.UniformBlock246
open UniformCert

-- Source tau = [0, 2], block indices = [0, 3, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((25756178062878991480677 : Rat) / 23529374322514912778645405696)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((25756178062878991480677 : Rat) / 23529374322514912778645405696), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock246

namespace Werner3CopyCertify.UniformBlock248
open UniformCert

-- Source tau = [0, 2], block indices = [0, 3, 5]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((38071131421804094192181 : Rat) / 94117497290059651114581622784), ((-6633137503 : Rat) / 144115188075855872)],
    [((-6633137503 : Rat) / 144115188075855872), ((87737991809200353583537 : Rat) / 188234994580119302229163245568)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((38071131421804094192181 : Rat) / 94117497290059651114581622784), [((1 : Rat) / 1), ((-4331911919197542072091 : Rat) / 38071131421804094192181)]⟩,
    ⟨((3302753695101866363297449695663402740833499635 : Rat) / 7166319216842303334932388124490788204612577088503808), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock248

namespace Werner3CopyCertify.UniformBlock252
open UniformCert

-- Source tau = [0, 2], block indices = [1, 1, 1]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((3553358713054103803589 : Rat) / 5882343580628728194661351424)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((3553358713054103803589 : Rat) / 5882343580628728194661351424), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock252

namespace Werner3CopyCertify.UniformBlock253
open UniformCert

-- Source tau = [0, 2], block indices = [1, 1, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((7911974750253619681775 : Rat) / 11764687161257456389322702848)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((7911974750253619681775 : Rat) / 11764687161257456389322702848), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock253

namespace Werner3CopyCertify.UniformBlock254
open UniformCert

-- Source tau = [0, 2], block indices = [1, 1, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((19213454135662979202525 : Rat) / 23529374322514912778645405696)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((19213454135662979202525 : Rat) / 23529374322514912778645405696), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock254

namespace Werner3CopyCertify.UniformBlock256
open UniformCert

-- Source tau = [0, 2], block indices = [1, 1, 5]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((38207875787180608306471 : Rat) / 94117497290059651114581622784), ((-10428174187 : Rat) / 144115188075855872)],
    [((-10428174187 : Rat) / 144115188075855872), ((202179508255806375883141 : Rat) / 188234994580119302229163245568)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((38207875787180608306471 : Rat) / 94117497290059651114581622784), [((1 : Rat) / 1), ((-6810341566973760650839 : Rat) / 38207875787180608306471)]⟩,
    ⟨((7632088033633405094598031870501964367267297569 : Rat) / 7192059291717813322802674706508669650945434376470528), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock256

namespace Werner3CopyCertify.UniformBlock257
open UniformCert

-- Source tau = [0, 2], block indices = [1, 2, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((7911974750253619681775 : Rat) / 11764687161257456389322702848)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((7911974750253619681775 : Rat) / 11764687161257456389322702848), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock257

namespace Werner3CopyCertify.UniformBlock258
open UniformCert

-- Source tau = [0, 2], block indices = [1, 2, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((39753988938332071722595 : Rat) / 23529374322514912778645405696)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((39753988938332071722595 : Rat) / 23529374322514912778645405696), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock258

namespace Werner3CopyCertify.UniformBlock260
open UniformCert

-- Source tau = [0, 2], block indices = [1, 2, 5]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((45038891628619602088931 : Rat) / 94117497290059651114581622784), ((-18603702747 : Rat) / 144115188075855872)],
    [((-18603702747 : Rat) / 144115188075855872), ((107049948488705661679845 : Rat) / 188234994580119302229163245568)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((45038891628619602088931 : Rat) / 94117497290059651114581622784), [((1 : Rat) / 1), ((-12149544862365467457159 : Rat) / 45038891628619602088931)]⟩,
    ⟨((4526188148106862798938444894082181989539593133 : Rat) / 8477895521607791412262019621162286976526140527607808), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock260

namespace Werner3CopyCertify.UniformBlock261
open UniformCert

-- Source tau = [0, 2], block indices = [1, 3, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((6535821203781630277357 : Rat) / 1470585895157182048665337856)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((6535821203781630277357 : Rat) / 1470585895157182048665337856), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock261

namespace Werner3CopyCertify.UniformBlock263
open UniformCert

-- Source tau = [0, 2], block indices = [1, 3, 5]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((50045386512955223079355 : Rat) / 47058748645029825557290811392), ((-56065503157 : Rat) / 36028797018963968)],
    [((-56065503157 : Rat) / 36028797018963968), ((426308330956929295105709 : Rat) / 94117497290059651114581622784)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((50045386512955223079355 : Rat) / 47058748645029825557290811392), [((1 : Rat) / 1), ((-73229545225550173235858 : Rat) / 50045386512955223079355)]⟩,
    ⟨((10609632608550564610194287886051783956226545367 : Rat) / 4710146529513051021147705558966773105066225508024320), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock263

namespace Werner3CopyCertify.UniformBlock267
open UniformCert

-- Source tau = [0, 2], block indices = [2, 2, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((3553358713054103803589 : Rat) / 5882343580628728194661351424)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((3553358713054103803589 : Rat) / 5882343580628728194661351424), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock267

namespace Werner3CopyCertify.UniformBlock268
open UniformCert

-- Source tau = [0, 2], block indices = [2, 2, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((19213454135662979202525 : Rat) / 23529374322514912778645405696)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((19213454135662979202525 : Rat) / 23529374322514912778645405696), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock268

namespace Werner3CopyCertify.UniformBlock270
open UniformCert

-- Source tau = [0, 2], block indices = [2, 2, 5]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((38207875787180608306471 : Rat) / 94117497290059651114581622784), ((-10428174187 : Rat) / 144115188075855872)],
    [((-10428174187 : Rat) / 144115188075855872), ((202179508255806375883141 : Rat) / 188234994580119302229163245568)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((38207875787180608306471 : Rat) / 94117497290059651114581622784), [((1 : Rat) / 1), ((-6810341566973760650839 : Rat) / 38207875787180608306471)]⟩,
    ⟨((7632088033633405094598031870501964367267297569 : Rat) / 7192059291717813322802674706508669650945434376470528), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock270

namespace Werner3CopyCertify.UniformBlock271
open UniformCert

-- Source tau = [0, 2], block indices = [2, 3, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((6535821203781630277357 : Rat) / 1470585895157182048665337856)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((6535821203781630277357 : Rat) / 1470585895157182048665337856), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock271

namespace Werner3CopyCertify.UniformBlock273
open UniformCert

-- Source tau = [0, 2], block indices = [2, 3, 5]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((50045386512955223079355 : Rat) / 47058748645029825557290811392), ((-56065503157 : Rat) / 36028797018963968)],
    [((-56065503157 : Rat) / 36028797018963968), ((426308330956929295105709 : Rat) / 94117497290059651114581622784)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((50045386512955223079355 : Rat) / 47058748645029825557290811392), [((1 : Rat) / 1), ((-73229545225550173235858 : Rat) / 50045386512955223079355)]⟩,
    ⟨((10609632608550564610194287886051783956226545367 : Rat) / 4710146529513051021147705558966773105066225508024320), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock273

namespace Werner3CopyCertify.UniformBlock277
open UniformCert

-- Source tau = [0, 2], block indices = [3, 3, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((61073414125169915864201 : Rat) / 5882343580628728194661351424)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((61073414125169915864201 : Rat) / 5882343580628728194661351424), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock277

namespace Werner3CopyCertify.UniformBlock279
open UniformCert

-- Source tau = [0, 2], block indices = [3, 3, 5]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((24540472117963519473861 : Rat) / 23529374322514912778645405696), ((9638782905 : Rat) / 36028797018963968)],
    [((9638782905 : Rat) / 36028797018963968), ((127569660365703217508409 : Rat) / 47058748645029825557290811392)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((24540472117963519473861 : Rat) / 23529374322514912778645405696), [((1 : Rat) / 1), ((2098270917990296024095 : Rat) / 8180157372654506491287)]⟩,
    ⟨((339041150898611841322442227090511057361439411 : Rat) / 128315989892178665050787258577699490063221069447168), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock279

namespace Werner3CopyCertify.UniformBlock287
open UniformCert

-- Source tau = [0, 3], block indices = [0, 0, 0]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((283075139587886500252941 : Rat) / 752939978320477208916652982272)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((283075139587886500252941 : Rat) / 752939978320477208916652982272), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock287

namespace Werner3CopyCertify.UniformBlock288
open UniformCert

-- Source tau = [0, 3], block indices = [0, 0, 1]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((143334699410018927984119 : Rat) / 376469989160238604458326491136)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((143334699410018927984119 : Rat) / 376469989160238604458326491136), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock288

namespace Werner3CopyCertify.UniformBlock289
open UniformCert

-- Source tau = [0, 3], block indices = [0, 0, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((143334699410018927984119 : Rat) / 376469989160238604458326491136)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((143334699410018927984119 : Rat) / 376469989160238604458326491136), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock289

namespace Werner3CopyCertify.UniformBlock290
open UniformCert

-- Source tau = [0, 3], block indices = [0, 0, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((75807894466002759137933 : Rat) / 188234994580119302229163245568)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((75807894466002759137933 : Rat) / 188234994580119302229163245568), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock290

namespace Werner3CopyCertify.UniformBlock292
open UniformCert

-- Source tau = [0, 3], block indices = [0, 0, 5]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((282220470889008917142935 : Rat) / 752939978320477208916652982272), ((-1050627527 : Rat) / 576460752303423488)],
    [((-1050627527 : Rat) / 576460752303423488), ((141684288988253208987699 : Rat) / 376469989160238604458326491136)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((282220470889008917142935 : Rat) / 752939978320477208916652982272), [((1 : Rat) / 1), ((-1372269428996438957638 : Rat) / 282220470889008917142935)]⟩,
    ⟨((39985265194146362342819359629205713386660487043 : Rat) / 106247537616382621662529196853559664365476356722524160), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock292

namespace Werner3CopyCertify.UniformBlock293
open UniformCert

-- Source tau = [0, 3], block indices = [0, 1, 1]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((73607557179386295080165 : Rat) / 188234994580119302229163245568)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((73607557179386295080165 : Rat) / 188234994580119302229163245568), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock293

namespace Werner3CopyCertify.UniformBlock294
open UniformCert

-- Source tau = [0, 3], block indices = [0, 1, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((73750843870959137193509 : Rat) / 188234994580119302229163245568)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((73750843870959137193509 : Rat) / 188234994580119302229163245568), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock294

namespace Werner3CopyCertify.UniformBlock295
open UniformCert

-- Source tau = [0, 3], block indices = [0, 1, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((39844913672263060816031 : Rat) / 94117497290059651114581622784)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((39844913672263060816031 : Rat) / 94117497290059651114581622784), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock295

namespace Werner3CopyCertify.UniformBlock297
open UniformCert

-- Source tau = [0, 3], block indices = [0, 1, 5]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((141730408049519181035539 : Rat) / 376469989160238604458326491136), ((-90150785 : Rat) / 36028797018963968)],
    [((-90150785 : Rat) / 36028797018963968), ((71599491500232174889165 : Rat) / 188234994580119302229163245568)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((141730408049519181035539 : Rat) / 376469989160238604458326491136), [((1 : Rat) / 1), ((-941998286367234954320 : Rat) / 141730408049519181035539)]⟩,
    ⟨((10147381466080227019825647009055610631007703735 : Rat) / 26678622591039340167451246494019329861751472392241152), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock297

namespace Werner3CopyCertify.UniformBlock298
open UniformCert

-- Source tau = [0, 3], block indices = [0, 2, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((73607557179386295080165 : Rat) / 188234994580119302229163245568)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((73607557179386295080165 : Rat) / 188234994580119302229163245568), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock298

namespace Werner3CopyCertify.UniformBlock299
open UniformCert

-- Source tau = [0, 3], block indices = [0, 2, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((39844913672263060816031 : Rat) / 94117497290059651114581622784)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((39844913672263060816031 : Rat) / 94117497290059651114581622784), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock299

namespace Werner3CopyCertify.UniformBlock301
open UniformCert

-- Source tau = [0, 3], block indices = [0, 2, 5]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((141730408049519181035539 : Rat) / 376469989160238604458326491136), ((-90150785 : Rat) / 36028797018963968)],
    [((-90150785 : Rat) / 36028797018963968), ((71599491500232174889165 : Rat) / 188234994580119302229163245568)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((141730408049519181035539 : Rat) / 376469989160238604458326491136), [((1 : Rat) / 1), ((-941998286367234954320 : Rat) / 141730408049519181035539)]⟩,
    ⟨((10147381466080227019825647009055610631007703735 : Rat) / 26678622591039340167451246494019329861751472392241152), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock301

namespace Werner3CopyCertify.UniformBlock302
open UniformCert

-- Source tau = [0, 3], block indices = [0, 3, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((28472301150162700496237 : Rat) / 47058748645029825557290811392)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((28472301150162700496237 : Rat) / 47058748645029825557290811392), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock302

namespace Werner3CopyCertify.UniformBlock304
open UniformCert

-- Source tau = [0, 3], block indices = [0, 3, 5]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((72225249124551038131151 : Rat) / 188234994580119302229163245568), ((-406066451 : Rat) / 144115188075855872)],
    [((-406066451 : Rat) / 144115188075855872), ((36532146221047768230071 : Rat) / 94117497290059651114581622784)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((72225249124551038131151 : Rat) / 188234994580119302229163245568), [((1 : Rat) / 1), ((-530380712981624037694 : Rat) / 72225249124551038131151)]⟩,
    ⟨((2638402710019349390373161500920584379073622903 : Rat) / 6797659688753815520386505751726084572800144201744384), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock304

namespace Werner3CopyCertify.UniformBlock308
open UniformCert

-- Source tau = [0, 3], block indices = [1, 1, 1]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((54354795567468176795695 : Rat) / 94117497290059651114581622784)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((54354795567468176795695 : Rat) / 94117497290059651114581622784), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock308

namespace Werner3CopyCertify.UniformBlock309
open UniformCert

-- Source tau = [0, 3], block indices = [1, 1, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((47556721132320793184591 : Rat) / 94117497290059651114581622784)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((47556721132320793184591 : Rat) / 94117497290059651114581622784), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock309

namespace Werner3CopyCertify.UniformBlock310
open UniformCert

-- Source tau = [0, 3], block indices = [1, 1, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((33220644916737990422325 : Rat) / 47058748645029825557290811392)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((33220644916737990422325 : Rat) / 47058748645029825557290811392), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock310

namespace Werner3CopyCertify.UniformBlock312
open UniformCert

-- Source tau = [0, 3], block indices = [1, 1, 5]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((74978187456819236449139 : Rat) / 188234994580119302229163245568), ((-2822722169 : Rat) / 144115188075855872)],
    [((-2822722169 : Rat) / 144115188075855872), ((38560000128632517539503 : Rat) / 94117497290059651114581622784)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((74978187456819236449139 : Rat) / 188234994580119302229163245568), [((1 : Rat) / 1), ((-3686877832079893398586 : Rat) / 74978187456819236449139)]⟩,
    ⟨((2884362383905241703286071050964119764149438219 : Rat) / 7056759354780769010972818171812039629779148499582976), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock312

namespace Werner3CopyCertify.UniformBlock313
open UniformCert

-- Source tau = [0, 3], block indices = [1, 2, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((47556721132320793184591 : Rat) / 94117497290059651114581622784)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((47556721132320793184591 : Rat) / 94117497290059651114581622784), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock313

namespace Werner3CopyCertify.UniformBlock314
open UniformCert

-- Source tau = [0, 3], block indices = [1, 2, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((25865757823352180415397 : Rat) / 47058748645029825557290811392)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((25865757823352180415397 : Rat) / 47058748645029825557290811392), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock314

namespace Werner3CopyCertify.UniformBlock316
open UniformCert

-- Source tau = [0, 3], block indices = [1, 2, 5]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((72943931297695058802395 : Rat) / 188234994580119302229163245568), ((-879682615 : Rat) / 144115188075855872)],
    [((-879682615 : Rat) / 144115188075855872), ((37425887226619523995245 : Rat) / 94117497290059651114581622784)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((72943931297695058802395 : Rat) / 188234994580119302229163245568), [((1 : Rat) / 1), ((-229798197507944078062 : Rat) / 14588786259539011760479)]⟩,
    ⟨((545866251293818773854737353561879353200732745 : Rat) / 1373060051247422413376934977259335700100344537153536), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock316

namespace Werner3CopyCertify.UniformBlock317
open UniformCert

-- Source tau = [0, 3], block indices = [1, 3, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((30160562025091944331271 : Rat) / 23529374322514912778645405696)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((30160562025091944331271 : Rat) / 23529374322514912778645405696), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock317

namespace Werner3CopyCertify.UniformBlock319
open UniformCert

-- Source tau = [0, 3], block indices = [1, 3, 5]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((39447408483088576234443 : Rat) / 94117497290059651114581622784), ((-699307095 : Rat) / 36028797018963968)],
    [((-699307095 : Rat) / 36028797018963968), ((20025441930155029768659 : Rat) / 47058748645029825557290811392)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((39447408483088576234443 : Rat) / 94117497290059651114581622784), [((1 : Rat) / 1), ((-608929884465647543620 : Rat) / 13149136161029525411481)]⟩,
    ⟨((87587023072701792460564247807193817169505793 : Rat) / 206260631167053620358806680690891535819309720797184), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock319

namespace Werner3CopyCertify.UniformBlock323
open UniformCert

-- Source tau = [0, 3], block indices = [2, 2, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((54354795567468176795695 : Rat) / 94117497290059651114581622784)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((54354795567468176795695 : Rat) / 94117497290059651114581622784), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock323

namespace Werner3CopyCertify.UniformBlock324
open UniformCert

-- Source tau = [0, 3], block indices = [2, 2, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((33220644916737990422325 : Rat) / 47058748645029825557290811392)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((33220644916737990422325 : Rat) / 47058748645029825557290811392), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock324

namespace Werner3CopyCertify.UniformBlock326
open UniformCert

-- Source tau = [0, 3], block indices = [2, 2, 5]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((74978187456819236449139 : Rat) / 188234994580119302229163245568), ((-2822722169 : Rat) / 144115188075855872)],
    [((-2822722169 : Rat) / 144115188075855872), ((38560000128632517539503 : Rat) / 94117497290059651114581622784)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((74978187456819236449139 : Rat) / 188234994580119302229163245568), [((1 : Rat) / 1), ((-3686877832079893398586 : Rat) / 74978187456819236449139)]⟩,
    ⟨((2884362383905241703286071050964119764149438219 : Rat) / 7056759354780769010972818171812039629779148499582976), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock326

namespace Werner3CopyCertify.UniformBlock327
open UniformCert

-- Source tau = [0, 3], block indices = [2, 3, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((30160562025091944331271 : Rat) / 23529374322514912778645405696)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((30160562025091944331271 : Rat) / 23529374322514912778645405696), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock327

namespace Werner3CopyCertify.UniformBlock329
open UniformCert

-- Source tau = [0, 3], block indices = [2, 3, 5]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((39447408483088576234443 : Rat) / 94117497290059651114581622784), ((-699307095 : Rat) / 36028797018963968)],
    [((-699307095 : Rat) / 36028797018963968), ((20025441930155029768659 : Rat) / 47058748645029825557290811392)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((39447408483088576234443 : Rat) / 94117497290059651114581622784), [((1 : Rat) / 1), ((-608929884465647543620 : Rat) / 13149136161029525411481)]⟩,
    ⟨((87587023072701792460564247807193817169505793 : Rat) / 206260631167053620358806680690891535819309720797184), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock329

namespace Werner3CopyCertify.UniformBlock333
open UniformCert

-- Source tau = [0, 3], block indices = [3, 3, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((101774269922037075593741 : Rat) / 11764687161257456389322702848)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((101774269922037075593741 : Rat) / 11764687161257456389322702848), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock333

namespace Werner3CopyCertify.UniformBlock335
open UniformCert

-- Source tau = [0, 3], block indices = [3, 3, 5]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((33787389218588677546167 : Rat) / 47058748645029825557290811392), ((-5028720699 : Rat) / 36028797018963968)],
    [((-5028720699 : Rat) / 36028797018963968), ((13679182218434104069623 : Rat) / 23529374322514912778645405696)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((33787389218588677546167 : Rat) / 47058748645029825557290811392), [((1 : Rat) / 1), ((-2189408870685117499802 : Rat) / 11262463072862892515389)]⟩,
    ⟨((146871017797524776358582794653213176849869541 : Rat) / 264998709434892544333479032657687731597109828255744), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock335

end

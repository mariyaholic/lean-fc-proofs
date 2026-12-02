module

public import Werner3CopyCertify.UniformCert

@[expose] public section

namespace Werner3CopyCertify.UniformBlock000
open UniformCert

-- Source tau = [], block indices = [0, 0, 0]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((17976765277541601011401499 : Rat) / 47058748645029825557290811392000)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((17976765277541601011401499 : Rat) / 47058748645029825557290811392000), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock000

namespace Werner3CopyCertify.UniformBlock001
open UniformCert

-- Source tau = [], block indices = [0, 0, 1]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((1327376072300467682862916171 : Rat) / 1176468716125745638932270284800000), ((335752906159317 : Rat) / 450359962737049600000), ((10888163317079 : Rat) / 14411518807585587200)],
    [((335752906159317 : Rat) / 450359962737049600000), ((663433496222628478208096621 : Rat) / 588234358062872819466135142400000), ((680120449083359 : Rat) / 900719925474099200000)],
    [((10888163317079 : Rat) / 14411518807585587200), ((680120449083359 : Rat) / 900719925474099200000), ((1338628016848215008357817821 : Rat) / 1176468716125745638932270284800000)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((1327376072300467682862916171 : Rat) / 1176468716125745638932270284800000), [((1 : Rat) / 1), ((877082385485871421105445796 : Rat) / 1327376072300467682862916171), ((888843409888829473047070375 : Rat) / 1327376072300467682862916171)]⟩,
    ⟨((495988992983766374818318064279984368068234675444321383 : Rat) / 780808211797683066686029948576123947169359518048347750400000), [((0 : Rat) / 1), ((1 : Rat) / 1), ((199782417810500743889700740735468463151234750606027883 : Rat) / 495988992983766374818318064279984368068234675444321383)]⟩,
    ⟨((154299121736529025633075787876968765646338802176733731203749995180853202081801 : Rat) / 291757766894056544326299206277098146554828012021355118752672260246045208136069939200), [((0 : Rat) / 1), ((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 3 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 3 (decodeMatrix matrix) x :=
  check_sound 3 matrix squares checked x

end Werner3CopyCertify.UniformBlock001

namespace Werner3CopyCertify.UniformBlock002
open UniformCert

-- Source tau = [], block indices = [0, 0, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((5046648342197846153176907 : Rat) / 11764687161257456389322702848000), ((63240614528411 : Rat) / 900719925474099200000)],
    [((63240614528411 : Rat) / 900719925474099200000), ((156569069875405173153716621 : Rat) / 294117179031436409733067571200000)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((5046648342197846153176907 : Rat) / 11764687161257456389322702848000), [((1 : Rat) / 1), ((41300632126063866561904967 : Rat) / 252332417109892307658845350)]⟩,
    ⟨((77309161478604766446943433403054170363429319987853611 : Rat) / 148430597397090567551243146829118044718762137841827840000000), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock002

namespace Werner3CopyCertify.UniformBlock003
open UniformCert

-- Source tau = [], block indices = [0, 0, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((167101714543403739392690182506673 : Rat) / 588234358062872819466135142400000), ((10234682207691744073 : Rat) / 36028797018963968000), ((-255859292954813725959 : Rat) / 900719925474099200000)],
    [((10234682207691744073 : Rat) / 36028797018963968000), ((167101714543403739392690182506673 : Rat) / 588234358062872819466135142400000), ((-10234218825736781283 : Rat) / 36028797018963968000)],
    [((-255859292954813725959 : Rat) / 900719925474099200000), ((-10234218825736781283 : Rat) / 36028797018963968000), ((167101714543403739392690182506673 : Rat) / 588234358062872819466135142400000)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((167101714543403739392690182506673 : Rat) / 588234358062872819466135142400000), [((1 : Rat) / 1), ((167099437576286287782637813159525 : Rat) / 167101714543403739392690182506673), ((-167094368281545524716770507565923 : Rat) / 167101714543403739392690182506673)]⟩,
    ⟨((95120629248872204990215950701463038729035418073270323912913 : Rat) / 12286871223205564713428436481806131960157143195377125975654400000), [((0 : Rat) / 1), ((1 : Rat) / 1), ((1527413854825290954762087925433762962048420913371701328375 : Rat) / 31706876416290734996738650233821012909678472691090107970971)]⟩,
    ⟨((77584786205704795850344546561350561930211169688579894002488503686729288053000908729 : Rat) / 3108512349152603659818532900045341933299199809209458515487228883140519271254823691878400), [((0 : Rat) / 1), ((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 3 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 3 (decodeMatrix matrix) x :=
  check_sound 3 matrix squares checked x

end Werner3CopyCertify.UniformBlock003

namespace Werner3CopyCertify.UniformBlock004
open UniformCert

-- Source tau = [], block indices = [0, 0, 4]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((81992593585619556651067073502393 : Rat) / 5882343580628728194661351424000)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((81992593585619556651067073502393 : Rat) / 5882343580628728194661351424000), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock004

namespace Werner3CopyCertify.UniformBlock008
open UniformCert

-- Source tau = [], block indices = [0, 1, 4]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((7875568668508670927030950654571343 : Rat) / 147058589515718204866533785600000), ((1671378669558327284097 : Rat) / 112589990684262400000), ((69732165566001373653 : Rat) / 1801439850948198400)],
    [((1671378669558327284097 : Rat) / 112589990684262400000), ((3969739430388958484970927907285743 : Rat) / 73529294757859102433266892800000), ((2203595415906475082961 : Rat) / 56294995342131200000)],
    [((69732165566001373653 : Rat) / 1801439850948198400), ((2203595415906475082961 : Rat) / 56294995342131200000), ((11448929633510936998104551697210393 : Rat) / 147058589515718204866533785600000)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((7875568668508670927030950654571343 : Rat) / 147058589515718204866533785600000), [((1 : Rat) / 1), ((727686325099061047191234363855406 : Rat) / 2625189556169556975676983551523781), ((1897503249343401056578799658068375 : Rat) / 2625189556169556975676983551523781)]⟩,
    ⟨((9627027411767315298847243722207535232096924716574264938872713617029 : Rat) / 193028336670844669470150503930145858371329240150079299177676800000), [((0 : Rat) / 1), ((1 : Rat) / 1), ((58974903274546334575392310539166537975780663220009682196911577003 : Rat) / 103516423782444250525239179808683174538676609855637257407233479753)]⟩,
    ⟨((256399693999308343521777213235340898410449467089534895432786502753542196195510981495251162350487 : Rat) / 7611489636578799350344848426579965652827976687917826762860237971980008732689595822714021478400), [((0 : Rat) / 1), ((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 3 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 3 (decodeMatrix matrix) x :=
  check_sound 3 matrix squares checked x

end Werner3CopyCertify.UniformBlock008

namespace Werner3CopyCertify.UniformBlock011
open UniformCert

-- Source tau = [], block indices = [0, 2, 4]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((84509440821566642437003344009549 : Rat) / 1470585895157182048665337856000), ((8241640630453762502913 : Rat) / 112589990684262400000)],
    [((8241640630453762502913 : Rat) / 112589990684262400000), ((2312226639835262175639946551783009 : Rat) / 18382323689464775608316723200000)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((84509440821566642437003344009549 : Rat) / 1470585895157182048665337856000), [((1 : Rat) / 1), ((1794126397684266374857795997179287 : Rat) / 1408490680359444040616722400159150)]⟩,
    ⟨((3370330099744631361281730217182520124560395648724746281090198044293 : Rat) / 103565326399847069341884601135822858121482386120413145989120000000), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock011

namespace Werner3CopyCertify.UniformBlock013
open UniformCert

-- Source tau = [], block indices = [0, 3, 4]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((677824051097163767228164687959 : Rat) / 73529294757859102433266892800000), ((36821520416792811 : Rat) / 4503599627370496000), ((-879790997458980897 : Rat) / 112589990684262400000)],
    [((36821520416792811 : Rat) / 4503599627370496000), ((677824051097163767228164687959 : Rat) / 73529294757859102433266892800000), ((-30495400696075281 : Rat) / 4503599627370496000)],
    [((-879790997458980897 : Rat) / 112589990684262400000), ((-30495400696075281 : Rat) / 4503599627370496000), ((677824051097163767228164687959 : Rat) / 73529294757859102433266892800000)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((677824051097163767228164687959 : Rat) / 73529294757859102433266892800000), [((1 : Rat) / 1), ((200392327040231950856093264725 : Rat) / 225941350365721255742721562653), ((-191522091748766702143280150903 : Rat) / 225941350365721255742721562653)]⟩,
    ⟨((680775566780395695058788076103957433954143328262829692049 : Rat) / 346110586438121556797532321415319908266717609838038220800000), [((0 : Rat) / 1), ((1 : Rat) / 1), ((55090171480030854380731088068315218003149333363806590875 : Rat) / 680775566780395695058788076103957433954143328262829692049)]⟩,
    ⟨((129237392575761615351782948865728760455982521106467352475676114707160197780833854367 : Rat) / 50056947313744308497001202906562172041770049911939052827932611323478322407651095347200), [((0 : Rat) / 1), ((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 3 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 3 (decodeMatrix matrix) x :=
  check_sound 3 matrix squares checked x

end Werner3CopyCertify.UniformBlock013

namespace Werner3CopyCertify.UniformBlock014
open UniformCert

-- Source tau = [], block indices = [0, 4, 4]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((34079272939257640914308386551 : Rat) / 735292947578591024332668928000)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((34079272939257640914308386551 : Rat) / 735292947578591024332668928000), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock014

namespace Werner3CopyCertify.UniformBlock024
open UniformCert

-- Source tau = [], block indices = [1, 4, 4]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((18948292557299081897471445656188419 : Rat) / 18382323689464775608316723200000), ((128075237546777613 : Rat) / 7036874417766400000), ((232108894413123149871 : Rat) / 225179981368524800)],
    [((128075237546777613 : Rat) / 7036874417766400000), ((52824405525831683142146593479219 : Rat) / 9191161844732387804158361600000), ((80629974319022085501 : Rat) / 14073748835532800000)],
    [((232108894413123149871 : Rat) / 225179981368524800), ((80629974319022085501 : Rat) / 14073748835532800000), ((19053272237079134124073518407516769 : Rat) / 18382323689464775608316723200000)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((18948292557299081897471445656188419 : Rat) / 18382323689464775608316723200000), [((1 : Rat) / 1), ((111523020658427119519060338348 : Rat) / 6316097519099693965823815218729473), ((6315985998363148679715927467191125 : Rat) / 6316097519099693965823815218729473)]⟩,
    ⟨((333644078033545453614918736726901305101282642453095776029449267931 : Rat) / 58052274525158001203620390694475259570713475096689641311436800000), [((0 : Rat) / 1), ((1 : Rat) / 1), ((110510322054342731914802939115585805112250135017880299428529394477 : Rat) / 111214692677848484538306245575633768367094214151031925343149755977)]⟩,
    ⟨((74179879680607351607300519183895405483128251632022778209458543453603279224487104852711063331 : Rat) / 1022192239914279459662180788433369343579255096120100567375637067153374795159552648904127283200), [((0 : Rat) / 1), ((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 3 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 3 (decodeMatrix matrix) x :=
  check_sound 3 matrix squares checked x

end Werner3CopyCertify.UniformBlock024

namespace Werner3CopyCertify.UniformBlock030
open UniformCert

-- Source tau = [], block indices = [2, 4, 4]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((77373402333240200720320698452493 : Rat) / 183823236894647756083167232000), ((10894305673113576444279 : Rat) / 14073748835532800000)],
    [((10894305673113576444279 : Rat) / 14073748835532800000), ((6543505845979424131438998758077719 : Rat) / 4595580922366193902079180800000)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((77373402333240200720320698452493 : Rat) / 183823236894647756083167232000), [((1 : Rat) / 1), ((2371586225241465160299393030678321 : Rat) / 1289556705554003345338678307541550)]⟩,
    ⟨((3180011763991056227862209101054616113306921789008267161305311777 : Rat) / 11852524388706754033043602694349900902714178081923771924480000000), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock030

namespace Werner3CopyCertify.UniformBlock033
open UniformCert

-- Source tau = [], block indices = [3, 4, 4]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((57209723324966450731257690359936997 : Rat) / 9191161844732387804158361600000), ((578397985681996820277 : Rat) / 562949953421312000), ((-11323412468698188372651 : Rat) / 14073748835532800000)],
    [((578397985681996820277 : Rat) / 562949953421312000), ((57209723324966450731257690359936997 : Rat) / 9191161844732387804158361600000), ((2472706857353508944433 : Rat) / 562949953421312000)],
    [((-11323412468698188372651 : Rat) / 14073748835532800000), ((2472706857353508944433 : Rat) / 562949953421312000), ((57209723324966450731257690359936997 : Rat) / 9191161844732387804158361600000)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((57209723324966450731257690359936997 : Rat) / 9191161844732387804158361600000), [((1 : Rat) / 1), ((3147792839465092102411925762088075 : Rat) / 19069907774988816910419230119978999), ((-2464998673551732189351630186646749 : Rat) / 19069907774988816910419230119978999)]⟩,
    ⟨((132657293544896708456624510723463411626854053656401741698568553938641 : Rat) / 21909326090505339924321715096410773923137159694537032781004800000), [((0 : Rat) / 1), ((1 : Rat) / 1), ((33048158903598019113083192233897930209934880625248932906257412137375 : Rat) / 44219097848298902818874836907821137208951351218800580566189517979547)]⟩,
    ⟨((556477277285770287310479835932546331146189482599803024793412269106007855315095275368817893181612941 : Rat) / 203212442475886451935442904827913452287010558526095484304604082571166093272458811107628915097600), [((0 : Rat) / 1), ((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 3 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 3 (decodeMatrix matrix) x :=
  check_sound 3 matrix squares checked x

end Werner3CopyCertify.UniformBlock033

namespace Werner3CopyCertify.UniformBlock034
open UniformCert

-- Source tau = [], block indices = [4, 4, 4]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((2444330668507171417370405861424957 : Rat) / 91911618447323878041583616000)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((2444330668507171417370405861424957 : Rat) / 91911618447323878041583616000), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock034

namespace Werner3CopyCertify.UniformBlock035
open UniformCert

-- Source tau = [0], block indices = [0, 0, 0]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((140598981394453036457925 : Rat) / 376469989160238604458326491136)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((140598981394453036457925 : Rat) / 376469989160238604458326491136), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock035

namespace Werner3CopyCertify.UniformBlock036
open UniformCert

-- Source tau = [0], block indices = [0, 0, 1]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((281431506187866466067859 : Rat) / 752939978320477208916652982272), ((45740619 : Rat) / 288230376151711744)],
    [((45740619 : Rat) / 288230376151711744), ((281471211877094433239871 : Rat) / 752939978320477208916652982272)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((281431506187866466067859 : Rat) / 752939978320477208916652982272), [((1 : Rat) / 1), ((13276394134614637308 : Rat) / 31270167354207385118651)]⟩,
    ⟨((8801650314424537388675020269000382166209552245 : Rat) / 23544559129754602714707633326862756542186271719555072), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock036

namespace Werner3CopyCertify.UniformBlock037
open UniformCert

-- Source tau = [0], block indices = [0, 0, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((62630560778153994419505 : Rat) / 47058748645029825557290811392)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((62630560778153994419505 : Rat) / 47058748645029825557290811392), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock037

namespace Werner3CopyCertify.UniformBlock038
open UniformCert

-- Source tau = [0], block indices = [0, 0, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((140448442553457249026227 : Rat) / 376469989160238604458326491136), ((-167755561 : Rat) / 1152921504606846976), ((-76778565 : Rat) / 576460752303423488)],
    [((-167755561 : Rat) / 1152921504606846976), ((281273614295315241568519 : Rat) / 752939978320477208916652982272), ((-348375229 : Rat) / 576460752303423488)],
    [((-76778565 : Rat) / 576460752303423488), ((-348375229 : Rat) / 576460752303423488), ((281590666885680108888315 : Rat) / 752939978320477208916652982272)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((140448442553457249026227 : Rat) / 376469989160238604458326491136), [((1 : Rat) / 1), ((-109556347034702853517 : Rat) / 280896885106914498052454), ((-50141879421609697305 : Rat) / 140448442553457249026227)]⟩,
    ⟨((79008870115724573149157955330075566947337826337 : Rat) / 211498494582689779543941464880752411676327894988095488), [((0 : Rat) / 1), ((1 : Rat) / 1), ((-127826863499647836613779575905127331478253974 : Rat) / 79008870115724573149157955330075566947337826337)]⟩,
    ⟨((22248099427280427002481110373131906695413865914320512560596228436696511 : Rat) / 59488936952059059735332146122106016930167260683956036780669036778885075697664), [((0 : Rat) / 1), ((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 3 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 3 (decodeMatrix matrix) x :=
  check_sound 3 matrix squares checked x

end Werner3CopyCertify.UniformBlock038

namespace Werner3CopyCertify.UniformBlock039
open UniformCert

-- Source tau = [0], block indices = [0, 0, 4]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((22702200753722854113251 : Rat) / 47058748645029825557290811392), ((-63479208681 : Rat) / 576460752303423488), ((8105881183 : Rat) / 72057594037927936)],
    [((-63479208681 : Rat) / 576460752303423488), ((183175446053508605783315 : Rat) / 376469989160238604458326491136), ((-16469695737 : Rat) / 144115188075855872)],
    [((8105881183 : Rat) / 72057594037927936), ((-16469695737 : Rat) / 144115188075855872), ((185718150733238868387203 : Rat) / 376469989160238604458326491136)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((22702200753722854113251 : Rat) / 47058748645029825557290811392), [((1 : Rat) / 1), ((-41456451126195202478157 : Rat) / 181617606029782832906008), ((5293718590388879617051 : Rat) / 22702200753722854113251)]⟩,
    ⟨((31549248655697253113191736778418881322547539871 : Rat) / 68373578173340828511788213462086786850732444733145088), [((0 : Rat) / 1), ((1 : Rat) / 1), ((-6058162826876819632989971282544368001444373992 : Rat) / 31549248655697253113191736778418881322547539871)]⟩,
    ⟨((5345634253700291966286489933776136702252531315821688535046897204803037 : Rat) / 11877345299424017243151169819697636569483897608821569538137001073624488083456), [((0 : Rat) / 1), ((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 3 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 3 (decodeMatrix matrix) x :=
  check_sound 3 matrix squares checked x

end Werner3CopyCertify.UniformBlock039

namespace Werner3CopyCertify.UniformBlock041
open UniformCert

-- Source tau = [0], block indices = [0, 1, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((354607215141251417322957 : Rat) / 376469989160238604458326491136), ((-13590365037 : Rat) / 288230376151711744)],
    [((-13590365037 : Rat) / 288230376151711744), ((618490183965713932034733 : Rat) / 376469989160238604458326491136)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((354607215141251417322957 : Rat) / 376469989160238604458326491136), [((1 : Rat) / 1), ((-5916985163597107365526 : Rat) / 118202405047083805774319)]⟩,
    ⟨((73001995102482011141433204582956943737747651799 : Rat) / 44499658146789773270298567269841153180548562769936384), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock041

namespace Werner3CopyCertify.UniformBlock044
open UniformCert

-- Source tau = [0], block indices = [0, 2, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((888319082181309498946065 : Rat) / 94117497290059651114581622784)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((888319082181309498946065 : Rat) / 94117497290059651114581622784), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock044

namespace Werner3CopyCertify.UniformBlock045
open UniformCert

-- Source tau = [0], block indices = [0, 2, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((3848788018685772552725781 : Rat) / 47058748645029825557290811392), ((-597896802884613 : Rat) / 576460752303423488), ((10014463058727 : Rat) / 72057594037927936)],
    [((-597896802884613 : Rat) / 576460752303423488), ((4993257585192542764547614323 : Rat) / 376469989160238604458326491136), ((-8005904038437 : Rat) / 4503599627370496)],
    [((10014463058727 : Rat) / 72057594037927936), ((-8005904038437 : Rat) / 4503599627370496), ((90764783113508202224184033 : Rat) / 376469989160238604458326491136)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((3848788018685772552725781 : Rat) / 47058748645029825557290811392), [((1 : Rat) / 1), ((-130156419728198037614777587 : Rat) / 10263434716495393473935416), ((2180052896980877700675073 : Rat) / 1282929339561924184241927)]⟩,
    ⟨((425892458880520191937839858472950380142826545935661 : Rat) / 3863875156465837355603499491539286076015756688360472576), [((0 : Rat) / 1), ((1 : Rat) / 1), ((-19579109585989678579237073560419954302807684570216 : Rat) / 141964152960173397312613286157650126714275515311887)]⟩,
    ⟨((151495804573387488654255113991309141488403527950666884080844022746932987247 : Rat) / 53445243126058934077818738277665560780148749136684108204300071259003409380933632), [((0 : Rat) / 1), ((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 3 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 3 (decodeMatrix matrix) x :=
  check_sound 3 matrix squares checked x

end Werner3CopyCertify.UniformBlock045

namespace Werner3CopyCertify.UniformBlock046
open UniformCert

-- Source tau = [0], block indices = [0, 2, 4]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((274985337004646295163023 : Rat) / 94117497290059651114581622784), ((-193347150693 : Rat) / 288230376151711744), ((-263167788495 : Rat) / 144115188075855872)],
    [((-193347150693 : Rat) / 288230376151711744), ((332097935471397791665047 : Rat) / 188234994580119302229163245568), ((-14179372473 : Rat) / 144115188075855872)],
    [((-263167788495 : Rat) / 144115188075855872), ((-14179372473 : Rat) / 144115188075855872), ((977727652272315299982921 : Rat) / 188234994580119302229163245568)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((274985337004646295163023 : Rat) / 94117497290059651114581622784), [((1 : Rat) / 1), ((-42089826835394339663507 : Rat) / 183323558003097530108682), ((-57289112390365608564505 : Rat) / 91661779001548765054341)]⟩,
    ⟨((18522238188999763091650129865857324461896006969 : Rat) / 11502636315707083370782350054514638992304722298273792), [((0 : Rat) / 1), ((1 : Rat) / 1), ((-5954312378981472184084626403027766401310033698 : Rat) / 18522238188999763091650129865857324461896006969)]⟩,
    ⟨((13550275385235875861589024975512614277325816803711240557240361537975733 : Rat) / 3486533405118049165483086506867049946597194399644863289956343741915586363392), [((0 : Rat) / 1), ((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 3 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 3 (decodeMatrix matrix) x :=
  check_sound 3 matrix squares checked x

end Werner3CopyCertify.UniformBlock046

namespace Werner3CopyCertify.UniformBlock054
open UniformCert

-- Source tau = [0], block indices = [1, 2, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((14415726493407679863886419 : Rat) / 188234994580119302229163245568), ((-1190503806237 : Rat) / 36028797018963968)],
    [((-1190503806237 : Rat) / 36028797018963968), ((6152778541395265166785275 : Rat) / 188234994580119302229163245568)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((14415726493407679863886419 : Rat) / 188234994580119302229163245568), [((1 : Rat) / 1), ((-2073290405234084060172504 : Rat) / 4805242164469226621295473)]⟩,
    ⟨((16669991562446857565276327428081185785224607670027 : Rat) / 904514732785025617738235470557879357114823417385713664), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock054

namespace Werner3CopyCertify.UniformBlock060
open UniformCert

-- Source tau = [0], block indices = [2, 2, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((1088031800470443860415175034403 : Rat) / 5882343580628728194661351424)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((1088031800470443860415175034403 : Rat) / 5882343580628728194661351424), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock060

namespace Werner3CopyCertify.UniformBlock061
open UniformCert

-- Source tau = [0], block indices = [2, 2, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((708477556684313607200445 : Rat) / 94117497290059651114581622784), ((7470495492507 : Rat) / 288230376151711744), ((-4675033182195 : Rat) / 144115188075855872)],
    [((7470495492507 : Rat) / 288230376151711744), ((48829328060323977570388083 : Rat) / 188234994580119302229163245568), ((-37026891545409 : Rat) / 144115188075855872)],
    [((-4675033182195 : Rat) / 144115188075855872), ((-37026891545409 : Rat) / 144115188075855872), ((58228411909805968428233223 : Rat) / 188234994580119302229163245568)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((708477556684313607200445 : Rat) / 94117497290059651114581622784), [((1 : Rat) / 1), ((1626255471193749383773293 : Rat) / 472318371122875738133630), ((-203542008644075742790161 : Rat) / 47231837112287573813363)]⟩,
    ⟨((15128868119713939050969922911377158449197953339743 : Rat) / 88906846028405291716147054554945551006526313689251840), [((0 : Rat) / 1), ((1 : Rat) / 1), ((-4304037336073959544430104066448992431420342084930 : Rat) / 5042956039904646350323307637125719483065984446581)]⟩,
    ⟨((43278026514581510344432448103753707922911194752446996676909294799737069063 : Rat) / 949260802839231005367057471802215963804585460910958660193958217741510281003008), [((0 : Rat) / 1), ((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 3 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 3 (decodeMatrix matrix) x :=
  check_sound 3 matrix squares checked x

end Werner3CopyCertify.UniformBlock061

namespace Werner3CopyCertify.UniformBlock062
open UniformCert

-- Source tau = [0], block indices = [2, 2, 4]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((643295815525217487795689991 : Rat) / 23529374322514912778645405696), ((34711078593964995 : Rat) / 144115188075855872), ((-3661641779174451 : Rat) / 36028797018963968)],
    [((34711078593964995 : Rat) / 144115188075855872), ((215675564890856522770424745399 : Rat) / 94117497290059651114581622784), ((-35297230701039039 : Rat) / 36028797018963968)],
    [((-3661641779174451 : Rat) / 36028797018963968), ((-35297230701039039 : Rat) / 36028797018963968), ((39510906854431909138872707271 : Rat) / 94117497290059651114581622784)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((643295815525217487795689991 : Rat) / 23529374322514912778645405696), [((1 : Rat) / 1), ((7556270066837058184391488005 : Rat) / 857727754033623317060919988), ((-797104420035694962912764949 : Rat) / 214431938508405829265229997)]⟩,
    ⟨((13699265904834189029336311952330340982492584633433495137 : Rat) / 80727189565868493528897645364030994826425353613021806592), [((0 : Rat) / 1), ((1 : Rat) / 1), ((-2270128392679973313311373415073948551708833705537010092 : Rat) / 4566421968278063009778770650776780327497528211144498379)]⟩,
    ⟨((31401943627179162131962641135504742183579325423816411342431087691762786433250941 : Rat) / 429780207224679453449360484402419302124918211615961669110618633564562947179477467136), [((0 : Rat) / 1), ((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 3 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 3 (decodeMatrix matrix) x :=
  check_sound 3 matrix squares checked x

end Werner3CopyCertify.UniformBlock062

namespace Werner3CopyCertify.UniformBlock070
open UniformCert

-- Source tau = [1], block indices = [0, 0, 0]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((430174899201 : Rat) / 576460752303423488)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((430174899201 : Rat) / 576460752303423488), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock070

namespace Werner3CopyCertify.UniformBlock071
open UniformCert

-- Source tau = [1], block indices = [0, 0, 1]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((860768204595 : Rat) / 1152921504606846976), ((45740619 : Rat) / 288230376151711744)],
    [((45740619 : Rat) / 288230376151711744), ((860707406199 : Rat) / 1152921504606846976)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((860768204595 : Rat) / 1152921504606846976), [((1 : Rat) / 1), ((60987492 : Rat) / 286922734865)]⟩,
    ⟨((246956511746754993077943 : Rat) / 330799391186467230958475018240), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock071

namespace Werner3CopyCertify.UniformBlock072
open UniformCert

-- Source tau = [1], block indices = [0, 0, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((122762317437 : Rat) / 72057594037927936)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((122762317437 : Rat) / 72057594037927936), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock072

namespace Werner3CopyCertify.UniformBlock073
open UniformCert

-- Source tau = [1], block indices = [0, 0, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((429944390167 : Rat) / 576460752303423488), ((-76778565 : Rat) / 576460752303423488), ((-167755561 : Rat) / 1152921504606846976)],
    [((-76778565 : Rat) / 576460752303423488), ((860951117247 : Rat) / 1152921504606846976), ((-348375229 : Rat) / 576460752303423488)],
    [((-167755561 : Rat) / 1152921504606846976), ((-348375229 : Rat) / 576460752303423488), ((860465637979 : Rat) / 1152921504606846976)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((429944390167 : Rat) / 576460752303423488), [((1 : Rat) / 1), ((-76778565 : Rat) / 429944390167), ((-167755561 : Rat) / 859888780334)]⟩,
    ⟨((370161091278462643991799 : Rat) / 495692133208610904189008084992), [((0 : Rat) / 1), ((1 : Rat) / 1), ((-299576830794632296451 : Rat) / 370161091278462643991799)]⟩,
    ⟨((637021357416489398130950593623488299 : Rat) / 853533364607355146388072992362167583899648), [((0 : Rat) / 1), ((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 3 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 3 (decodeMatrix matrix) x :=
  check_sound 3 matrix squares checked x

end Werner3CopyCertify.UniformBlock073

namespace Werner3CopyCertify.UniformBlock074
open UniformCert

-- Source tau = [1], block indices = [0, 0, 4]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((61622962055 : Rat) / 72057594037927936), ((-8105881183 : Rat) / 72057594037927936), ((63479208681 : Rat) / 576460752303423488)],
    [((-8105881183 : Rat) / 72057594037927936), ((499262558375 : Rat) / 576460752303423488), ((-16469695737 : Rat) / 144115188075855872)],
    [((63479208681 : Rat) / 576460752303423488), ((-16469695737 : Rat) / 144115188075855872), ((495369102071 : Rat) / 576460752303423488)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((61622962055 : Rat) / 72057594037927936), [((1 : Rat) / 1), ((-8105881183 : Rat) / 61622962055), ((63479208681 : Rat) / 492983696440)]⟩,
    ⟨((30240395212201539624713 : Rat) / 35523219065390619447619747840), [((0 : Rat) / 1), ((1 : Rat) / 1), ((-3545090818675136888517 : Rat) / 30240395212201539624713)]⟩,
    ⟨((116232241883224372827205642087460513 : Rat) / 139459207791828362411236360608613035671552), [((0 : Rat) / 1), ((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 3 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 3 (decodeMatrix matrix) x :=
  check_sound 3 matrix squares checked x

end Werner3CopyCertify.UniformBlock074

namespace Werner3CopyCertify.UniformBlock076
open UniformCert

-- Source tau = [1], block indices = [0, 1, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((1161934481865 : Rat) / 576460752303423488), ((-13590365037 : Rat) / 288230376151711744)],
    [((-13590365037 : Rat) / 288230376151711744), ((757869937257 : Rat) / 576460752303423488)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((1161934481865 : Rat) / 576460752303423488), [((1 : Rat) / 1), ((-9060243358 : Rat) / 387311493955)]⟩,
    ⟨((293285473593472235432943 : Rat) / 223269875181062158598317015040), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock076

namespace Werner3CopyCertify.UniformBlock079
open UniformCert

-- Source tau = [1], block indices = [0, 2, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((1413939060189 : Rat) / 144115188075855872)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((1413939060189 : Rat) / 144115188075855872), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock079

namespace Werner3CopyCertify.UniformBlock080
open UniformCert

-- Source tau = [1], block indices = [0, 2, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((5920226230545 : Rat) / 72057594037927936), ((10014463058727 : Rat) / 72057594037927936), ((-597896802884613 : Rat) / 576460752303423488)],
    [((10014463058727 : Rat) / 72057594037927936), ((139196309958765 : Rat) / 576460752303423488), ((-8005904038437 : Rat) / 4503599627370496)],
    [((-597896802884613 : Rat) / 576460752303423488), ((-8005904038437 : Rat) / 4503599627370496), ((7646022272773335 : Rat) / 576460752303423488)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((5920226230545 : Rat) / 72057594037927936), [((1 : Rat) / 1), ((3338154352909 : Rat) / 1973408743515), ((-199298934294871 : Rat) / 15787269948120)]⟩,
    ⟨((2417542508454537236288077 : Rat) / 379197562962936862495672893440), [((0 : Rat) / 1), ((1 : Rat) / 1), ((-8796692199046231335441941 : Rat) / 2417542508454537236288077)]⟩,
    ⟨((957284726445982202166957347966444683419 : Rat) / 11148946985193664586769373869714499969220608), [((0 : Rat) / 1), ((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 3 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 3 (decodeMatrix matrix) x :=
  check_sound 3 matrix squares checked x

end Werner3CopyCertify.UniformBlock080

namespace Werner3CopyCertify.UniformBlock081
open UniformCert

-- Source tau = [1], block indices = [0, 2, 4]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((474786292803 : Rat) / 144115188075855872), ((263167788495 : Rat) / 144115188075855872), ((193347150693 : Rat) / 288230376151711744)],
    [((263167788495 : Rat) / 144115188075855872), ((1604565324981 : Rat) / 288230376151711744), ((-14179372473 : Rat) / 144115188075855872)],
    [((193347150693 : Rat) / 288230376151711744), ((-14179372473 : Rat) / 144115188075855872), ((615960116139 : Rat) / 288230376151711744)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((474786292803 : Rat) / 144115188075855872), [((1 : Rat) / 1), ((87722596165 : Rat) / 158262097601), ((64449050231 : Rat) / 316524195202)]⟩,
    ⟨((207770350801757269227231 : Rat) / 45615943922095146812145926144), [((0 : Rat) / 1), ((1 : Rat) / 1), ((-7149676160127052122297 : Rat) / 69256783600585756409077)]⟩,
    ⟨((77927810077726227467446314165628761 : Rat) / 39923817576509067627816276098664498200576), [((0 : Rat) / 1), ((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 3 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 3 (decodeMatrix matrix) x :=
  check_sound 3 matrix squares checked x

end Werner3CopyCertify.UniformBlock081

namespace Werner3CopyCertify.UniformBlock089
open UniformCert

-- Source tau = [1], block indices = [1, 2, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((9528739401663 : Rat) / 288230376151711744), ((-1190503806237 : Rat) / 36028797018963968)],
    [((-1190503806237 : Rat) / 36028797018963968), ((22181182703415 : Rat) / 288230376151711744)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((9528739401663 : Rat) / 288230376151711744), [((1 : Rat) / 1), ((-1058225605544 : Rat) / 1058748822407)]⟩,
    ⟨((13405728176774458635596481 : Rat) / 305163571332551465337312247808), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock089

namespace Werner3CopyCertify.UniformBlock095
open UniformCert

-- Source tau = [1], block indices = [2, 2, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((1666022922284816583 : Rat) / 9007199254740992)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((1666022922284816583 : Rat) / 9007199254740992), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock095

namespace Werner3CopyCertify.UniformBlock096
open UniformCert

-- Source tau = [1], block indices = [2, 2, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((1138560984729 : Rat) / 144115188075855872), ((-4675033182195 : Rat) / 144115188075855872), ((7470495492507 : Rat) / 288230376151711744)],
    [((-4675033182195 : Rat) / 144115188075855872), ((89268319321947 : Rat) / 288230376151711744), ((-37026891545409 : Rat) / 144115188075855872)],
    [((7470495492507 : Rat) / 288230376151711744), ((-37026891545409 : Rat) / 144115188075855872), ((74876194842327 : Rat) / 288230376151711744)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((1138560984729 : Rat) / 144115188075855872), [((1 : Rat) / 1), ((-519448131355 : Rat) / 126506776081), ((830055054723 : Rat) / 253013552162)]⟩,
    ⟨((6436172782561130863501257 : Rat) / 36463095655567000083065995264), [((0 : Rat) / 1), ((1 : Rat) / 1), ((-609752270171371695429697 : Rat) / 715130309173458984833473)]⟩,
    ⟨((19138064607508953864612474076659789627 : Rat) / 412244556021111997622189762554807476813824), [((0 : Rat) / 1), ((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 3 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 3 (decodeMatrix matrix) x :=
  check_sound 3 matrix squares checked x

end Werner3CopyCertify.UniformBlock096

namespace Werner3CopyCertify.UniformBlock097
open UniformCert

-- Source tau = [1], block indices = [2, 2, 4]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((985044908181339 : Rat) / 36028797018963968), ((3661641779174451 : Rat) / 36028797018963968), ((-34711078593964995 : Rat) / 144115188075855872)],
    [((3661641779174451 : Rat) / 36028797018963968), ((60500193826440987 : Rat) / 144115188075855872), ((-35297230701039039 : Rat) / 36028797018963968)],
    [((-34711078593964995 : Rat) / 144115188075855872), ((-35297230701039039 : Rat) / 36028797018963968), ((330248153092667211 : Rat) / 144115188075855872)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((985044908181339 : Rat) / 36028797018963968), [((1 : Rat) / 1), ((406849086574939 : Rat) / 109449434242371), ((-1285595503480185 : Rat) / 145932578989828)]⟩,
    ⟨((220923177656904397448474575407 : Rat) / 5257775266878438835036570517504), [((0 : Rat) / 1), ((1 : Rat) / 1), ((-147875233579900931477958380619 : Rat) / 73641059218968132482824858469)]⟩,
    ⟨((12636653899793668173175168017716989771451385 : Rat) / 42451180397787329363318711516118127337770319872), [((0 : Rat) / 1), ((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 3 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 3 (decodeMatrix matrix) x :=
  check_sound 3 matrix squares checked x

end Werner3CopyCertify.UniformBlock097

namespace Werner3CopyCertify.UniformBlock105
open UniformCert

-- Source tau = [2], block indices = [0, 0, 0]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((430174899201 : Rat) / 576460752303423488)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((430174899201 : Rat) / 576460752303423488), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock105

namespace Werner3CopyCertify.UniformBlock106
open UniformCert

-- Source tau = [2], block indices = [0, 0, 1]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((860768204595 : Rat) / 1152921504606846976), ((860585242119 : Rat) / 1152921504606846976)],
    [((860585242119 : Rat) / 1152921504606846976), ((860554842921 : Rat) / 576460752303423488)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((860768204595 : Rat) / 1152921504606846976), [((1 : Rat) / 1), ((286861747373 : Rat) / 286922734865)]⟩,
    ⟨((246956511746754993077943 : Rat) / 330799391186467230958475018240), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock106

namespace Werner3CopyCertify.UniformBlock107
open UniformCert

-- Source tau = [2], block indices = [0, 0, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((122762317437 : Rat) / 72057594037927936)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((122762317437 : Rat) / 72057594037927936), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock107

namespace Werner3CopyCertify.UniformBlock108
open UniformCert

-- Source tau = [2], block indices = [0, 0, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((860465637979 : Rat) / 1152921504606846976), ((-348375229 : Rat) / 576460752303423488), ((-167755561 : Rat) / 1152921504606846976)],
    [((-348375229 : Rat) / 576460752303423488), ((860951117247 : Rat) / 1152921504606846976), ((-76778565 : Rat) / 576460752303423488)],
    [((-167755561 : Rat) / 1152921504606846976), ((-76778565 : Rat) / 576460752303423488), ((429944390167 : Rat) / 576460752303423488)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((860465637979 : Rat) / 1152921504606846976), [((1 : Rat) / 1), ((-696750458 : Rat) / 860465637979), ((-167755561 : Rat) / 860465637979)]⟩,
    ⟨((740818366909471961914049 : Rat) / 992049338001239170775466901504), [((0 : Rat) / 1), ((1 : Rat) / 1), ((-132247517595633037208 : Rat) / 740818366909471961914049)]⟩,
    ⟨((637021357416489398130950593623488299 : Rat) / 854105426217655631900047617654023807565824), [((0 : Rat) / 1), ((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 3 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 3 (decodeMatrix matrix) x :=
  check_sound 3 matrix squares checked x

end Werner3CopyCertify.UniformBlock108

namespace Werner3CopyCertify.UniformBlock109
open UniformCert

-- Source tau = [2], block indices = [0, 0, 4]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((495369102071 : Rat) / 576460752303423488), ((-16469695737 : Rat) / 144115188075855872), ((63479208681 : Rat) / 576460752303423488)],
    [((-16469695737 : Rat) / 144115188075855872), ((499262558375 : Rat) / 576460752303423488), ((-8105881183 : Rat) / 72057594037927936)],
    [((63479208681 : Rat) / 576460752303423488), ((-8105881183 : Rat) / 72057594037927936), ((61622962055 : Rat) / 72057594037927936)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((495369102071 : Rat) / 576460752303423488), [((1 : Rat) / 1), ((-65878782948 : Rat) / 495369102071), ((63479208681 : Rat) / 495369102071)]⟩,
    ⟨((242979231197184275323921 : Rat) / 285560845247720038189810843648), [((0 : Rat) / 1), ((1 : Rat) / 1), ((-27941291654529005468356 : Rat) / 242979231197184275323921)]⟩,
    ⟨((116232241883224372827205642087460513 : Rat) / 140067990410036313477210611846128439656448), [((0 : Rat) / 1), ((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 3 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 3 (decodeMatrix matrix) x :=
  check_sound 3 matrix squares checked x

end Werner3CopyCertify.UniformBlock109

namespace Werner3CopyCertify.UniformBlock111
open UniformCert

-- Source tau = [2], block indices = [0, 1, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((1161934481865 : Rat) / 576460752303423488), ((1189115211939 : Rat) / 576460752303423488)],
    [((1189115211939 : Rat) / 576460752303423488), ((987082939635 : Rat) / 288230376151711744)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((1161934481865 : Rat) / 576460752303423488), [((1 : Rat) / 1), ((396371737313 : Rat) / 387311493955)]⟩,
    ⟨((293285473593472235432943 : Rat) / 223269875181062158598317015040), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock111

namespace Werner3CopyCertify.UniformBlock114
open UniformCert

-- Source tau = [2], block indices = [0, 2, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((1413939060189 : Rat) / 144115188075855872)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((1413939060189 : Rat) / 144115188075855872), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock114

namespace Werner3CopyCertify.UniformBlock115
open UniformCert

-- Source tau = [2], block indices = [0, 2, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((7646022272773335 : Rat) / 576460752303423488), ((-8005904038437 : Rat) / 4503599627370496), ((-597896802884613 : Rat) / 576460752303423488)],
    [((-8005904038437 : Rat) / 4503599627370496), ((139196309958765 : Rat) / 576460752303423488), ((10014463058727 : Rat) / 72057594037927936)],
    [((-597896802884613 : Rat) / 576460752303423488), ((10014463058727 : Rat) / 72057594037927936), ((5920226230545 : Rat) / 72057594037927936)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((7646022272773335 : Rat) / 576460752303423488), [((1 : Rat) / 1), ((-341585238973312 : Rat) / 2548674090924445), ((-199298934294871 : Rat) / 2548674090924445)]⟩,
    ⟨((4724602290828654807135762393 : Rat) / 1469210583830549522326164246364160), [((0 : Rat) / 1), ((1 : Rat) / 1), ((-14634012113320822027798712 : Rat) / 1574867430276218269045254131)]⟩,
    ⟨((957284726445982202166957347966444683419 : Rat) / 907849263635188119921972469030399950274428928), [((0 : Rat) / 1), ((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 3 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 3 (decodeMatrix matrix) x :=
  check_sound 3 matrix squares checked x

end Werner3CopyCertify.UniformBlock115

namespace Werner3CopyCertify.UniformBlock116
open UniformCert

-- Source tau = [2], block indices = [0, 2, 4]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((615960116139 : Rat) / 288230376151711744), ((-14179372473 : Rat) / 144115188075855872), ((193347150693 : Rat) / 288230376151711744)],
    [((-14179372473 : Rat) / 144115188075855872), ((1604565324981 : Rat) / 288230376151711744), ((263167788495 : Rat) / 144115188075855872)],
    [((193347150693 : Rat) / 288230376151711744), ((263167788495 : Rat) / 144115188075855872), ((474786292803 : Rat) / 144115188075855872)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((615960116139 : Rat) / 288230376151711744), [((1 : Rat) / 1), ((-9452914982 : Rat) / 205320038713), ((64449050231 : Rat) / 205320038713)]⟩,
    ⟨((329181341837665585808481 : Rat) / 59179471989732007239296745472), [((0 : Rat) / 1), ((1 : Rat) / 1), ((36631645073709621132132 : Rat) / 109727113945888528602827)]⟩,
    ⟨((77927810077726227467446314165628761 : Rat) / 31626687326665186074097051176880767500288), [((0 : Rat) / 1), ((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 3 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 3 (decodeMatrix matrix) x :=
  check_sound 3 matrix squares checked x

end Werner3CopyCertify.UniformBlock116

namespace Werner3CopyCertify.UniformBlock124
open UniformCert

-- Source tau = [2], block indices = [1, 2, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((9528739401663 : Rat) / 288230376151711744), ((19052769851559 : Rat) / 288230376151711744)],
    [((19052769851559 : Rat) / 288230376151711744), ((25378991502435 : Rat) / 144115188075855872)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((9528739401663 : Rat) / 288230376151711744), [((1 : Rat) / 1), ((2116974427951 : Rat) / 1058748822407)]⟩,
    ⟨((13405728176774458635596481 : Rat) / 305163571332551465337312247808), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock124

namespace Werner3CopyCertify.UniformBlock130
open UniformCert

-- Source tau = [2], block indices = [2, 2, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((1666022922284816583 : Rat) / 9007199254740992)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((1666022922284816583 : Rat) / 9007199254740992), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock130

namespace Werner3CopyCertify.UniformBlock131
open UniformCert

-- Source tau = [2], block indices = [2, 2, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((74876194842327 : Rat) / 288230376151711744), ((-37026891545409 : Rat) / 144115188075855872), ((7470495492507 : Rat) / 288230376151711744)],
    [((-37026891545409 : Rat) / 144115188075855872), ((89268319321947 : Rat) / 288230376151711744), ((-4675033182195 : Rat) / 144115188075855872)],
    [((7470495492507 : Rat) / 288230376151711744), ((-4675033182195 : Rat) / 144115188075855872), ((1138560984729 : Rat) / 144115188075855872)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((74876194842327 : Rat) / 288230376151711744), [((1 : Rat) / 1), ((-8228198121202 : Rat) / 8319577204703), ((830055054723 : Rat) / 8319577204703)]⟩,
    ⟨((133345475637249522442193505 : Rat) / 2397954867134752225396137132032), [((0 : Rat) / 1), ((1 : Rat) / 1), ((-1813320223527243438988084 : Rat) / 14816163959694391382465945)]⟩,
    ⟨((19138064607508953864612474076659789627 : Rat) / 4270468511228149346974500958197799536558080), [((0 : Rat) / 1), ((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 3 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 3 (decodeMatrix matrix) x :=
  check_sound 3 matrix squares checked x

end Werner3CopyCertify.UniformBlock131

namespace Werner3CopyCertify.UniformBlock132
open UniformCert

-- Source tau = [2], block indices = [2, 2, 4]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((330248153092667211 : Rat) / 144115188075855872), ((-35297230701039039 : Rat) / 36028797018963968), ((-34711078593964995 : Rat) / 144115188075855872)],
    [((-35297230701039039 : Rat) / 36028797018963968), ((60500193826440987 : Rat) / 144115188075855872), ((3661641779174451 : Rat) / 36028797018963968)],
    [((-34711078593964995 : Rat) / 144115188075855872), ((3661641779174451 : Rat) / 36028797018963968), ((985044908181339 : Rat) / 36028797018963968)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((330248153092667211 : Rat) / 144115188075855872), [((1 : Rat) / 1), ((-15687658089350684 : Rat) / 36694239232518579), ((-1285595503480185 : Rat) / 12231413077506193)]⟩,
    ⟨((1695012975279871475108447728923 : Rat) / 1762732396098288080145719855415296), [((0 : Rat) / 1), ((1 : Rat) / 1), ((-787877242161470702931557422896 : Rat) / 565004325093290491702815909641)]⟩,
    ⟨((12636653899793668173175168017716989771451385 : Rat) / 81425704574491572514086786544729593189291261952), [((0 : Rat) / 1), ((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 3 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 3 (decodeMatrix matrix) x :=
  check_sound 3 matrix squares checked x

end Werner3CopyCertify.UniformBlock132

namespace Werner3CopyCertify.UniformBlock140
open UniformCert

-- Source tau = [3], block indices = [0, 0, 0]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((430174899201 : Rat) / 576460752303423488)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((430174899201 : Rat) / 576460752303423488), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock140

namespace Werner3CopyCertify.UniformBlock141
open UniformCert

-- Source tau = [3], block indices = [0, 0, 1]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((860707406199 : Rat) / 1152921504606846976), ((860524443723 : Rat) / 1152921504606846976)],
    [((860524443723 : Rat) / 1152921504606846976), ((860554842921 : Rat) / 576460752303423488)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((860707406199 : Rat) / 1152921504606846976), [((1 : Rat) / 1), ((286841481241 : Rat) / 286902468733)]⟩,
    ⟨((246956511746754993077943 : Rat) / 330776025927069229989555601408), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock141

namespace Werner3CopyCertify.UniformBlock142
open UniformCert

-- Source tau = [3], block indices = [0, 0, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((122762317437 : Rat) / 72057594037927936)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((122762317437 : Rat) / 72057594037927936), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock142

namespace Werner3CopyCertify.UniformBlock143
open UniformCert

-- Source tau = [3], block indices = [0, 0, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((860951117247 : Rat) / 1152921504606846976), ((-348375229 : Rat) / 576460752303423488), ((-76778565 : Rat) / 576460752303423488)],
    [((-348375229 : Rat) / 576460752303423488), ((860465637979 : Rat) / 1152921504606846976), ((-167755561 : Rat) / 1152921504606846976)],
    [((-76778565 : Rat) / 576460752303423488), ((-167755561 : Rat) / 1152921504606846976), ((429944390167 : Rat) / 576460752303423488)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((860951117247 : Rat) / 1152921504606846976), [((1 : Rat) / 1), ((-696750458 : Rat) / 860951117247), ((-51185710 : Rat) / 286983705749)]⟩,
    ⟨((740818366909471961914049 : Rat) / 992609057489357161473163395072), [((0 : Rat) / 1), ((1 : Rat) / 1), ((-144536328668003926107 : Rat) / 740818366909471961914049)]⟩,
    ⟨((637021357416489398130950593623488299 : Rat) / 854105426217655631900047617654023807565824), [((0 : Rat) / 1), ((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 3 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 3 (decodeMatrix matrix) x :=
  check_sound 3 matrix squares checked x

end Werner3CopyCertify.UniformBlock143

namespace Werner3CopyCertify.UniformBlock144
open UniformCert

-- Source tau = [3], block indices = [0, 0, 4]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((499262558375 : Rat) / 576460752303423488), ((-16469695737 : Rat) / 144115188075855872), ((8105881183 : Rat) / 72057594037927936)],
    [((-16469695737 : Rat) / 144115188075855872), ((495369102071 : Rat) / 576460752303423488), ((-63479208681 : Rat) / 576460752303423488)],
    [((8105881183 : Rat) / 72057594037927936), ((-63479208681 : Rat) / 576460752303423488), ((61622962055 : Rat) / 72057594037927936)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((499262558375 : Rat) / 576460752303423488), [((1 : Rat) / 1), ((-65878782948 : Rat) / 499262558375), ((64847049464 : Rat) / 499262558375)]⟩,
    ⟨((242979231197184275323921 : Rat) / 287805269997784384889946112000), [((0 : Rat) / 1), ((1 : Rat) / 1), ((-27420747433239493513503 : Rat) / 242979231197184275323921)]⟩,
    ⟨((116232241883224372827205642087460513 : Rat) / 140067990410036313477210611846128439656448), [((0 : Rat) / 1), ((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 3 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 3 (decodeMatrix matrix) x :=
  check_sound 3 matrix squares checked x

end Werner3CopyCertify.UniformBlock144

namespace Werner3CopyCertify.UniformBlock146
open UniformCert

-- Source tau = [3], block indices = [0, 1, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((757869937257 : Rat) / 576460752303423488), ((785050667331 : Rat) / 576460752303423488)],
    [((785050667331 : Rat) / 576460752303423488), ((987082939635 : Rat) / 288230376151711744)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((757869937257 : Rat) / 576460752303423488), [((1 : Rat) / 1), ((261683555777 : Rat) / 252623312419)]⟩,
    ⟨((293285473593472235432943 : Rat) / 145627424726439525692286697472), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock146

namespace Werner3CopyCertify.UniformBlock149
open UniformCert

-- Source tau = [3], block indices = [0, 2, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((1413939060189 : Rat) / 144115188075855872)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((1413939060189 : Rat) / 144115188075855872), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock149

namespace Werner3CopyCertify.UniformBlock150
open UniformCert

-- Source tau = [3], block indices = [0, 2, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((139196309958765 : Rat) / 576460752303423488), ((-8005904038437 : Rat) / 4503599627370496), ((10014463058727 : Rat) / 72057594037927936)],
    [((-8005904038437 : Rat) / 4503599627370496), ((7646022272773335 : Rat) / 576460752303423488), ((-597896802884613 : Rat) / 576460752303423488)],
    [((10014463058727 : Rat) / 72057594037927936), ((-597896802884613 : Rat) / 576460752303423488), ((5920226230545 : Rat) / 72057594037927936)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((139196309958765 : Rat) / 576460752303423488), [((1 : Rat) / 1), ((-341585238973312 : Rat) / 46398769986255), ((26705234823272 : Rat) / 46398769986255)]⟩,
    ⟨((1574867430276218269045254131 : Rat) / 8915689950743354530633068052480), [((0 : Rat) / 1), ((1 : Rat) / 1), ((-125111391907688281742481241 : Rat) / 1574867430276218269045254131)]⟩,
    ⟨((957284726445982202166957347966444683419 : Rat) / 907849263635188119921972469030399950274428928), [((0 : Rat) / 1), ((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 3 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 3 (decodeMatrix matrix) x :=
  check_sound 3 matrix squares checked x

end Werner3CopyCertify.UniformBlock150

namespace Werner3CopyCertify.UniformBlock151
open UniformCert

-- Source tau = [3], block indices = [0, 2, 4]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((1604565324981 : Rat) / 288230376151711744), ((-14179372473 : Rat) / 144115188075855872), ((-263167788495 : Rat) / 144115188075855872)],
    [((-14179372473 : Rat) / 144115188075855872), ((615960116139 : Rat) / 288230376151711744), ((-193347150693 : Rat) / 288230376151711744)],
    [((-263167788495 : Rat) / 144115188075855872), ((-193347150693 : Rat) / 288230376151711744), ((474786292803 : Rat) / 144115188075855872)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((1604565324981 : Rat) / 288230376151711744), [((1 : Rat) / 1), ((-9452914982 : Rat) / 534855108327), ((-175445192330 : Rat) / 534855108327)]⟩,
    ⟨((109727113945888528602827 : Rat) / 51387163019918580741199364096), [((0 : Rat) / 1), ((1 : Rat) / 1), ((-36129372229969897861597 : Rat) / 109727113945888528602827)]⟩,
    ⟨((77927810077726227467446314165628761 : Rat) / 31626687326665186074097051176880767500288), [((0 : Rat) / 1), ((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 3 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 3 (decodeMatrix matrix) x :=
  check_sound 3 matrix squares checked x

end Werner3CopyCertify.UniformBlock151

namespace Werner3CopyCertify.UniformBlock159
open UniformCert

-- Source tau = [3], block indices = [1, 2, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((22181182703415 : Rat) / 288230376151711744), ((31705213153311 : Rat) / 288230376151711744)],
    [((31705213153311 : Rat) / 288230376151711744), ((25378991502435 : Rat) / 144115188075855872)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((22181182703415 : Rat) / 288230376151711744), [((1 : Rat) / 1), ((3522801461479 : Rat) / 2464575855935)]⟩,
    ⟨((13405728176774458635596481 : Rat) / 710365626010571982884191600640), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock159

namespace Werner3CopyCertify.UniformBlock165
open UniformCert

-- Source tau = [3], block indices = [2, 2, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((1666022922284816583 : Rat) / 9007199254740992)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((1666022922284816583 : Rat) / 9007199254740992), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock165

namespace Werner3CopyCertify.UniformBlock166
open UniformCert

-- Source tau = [3], block indices = [2, 2, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((89268319321947 : Rat) / 288230376151711744), ((-37026891545409 : Rat) / 144115188075855872), ((-4675033182195 : Rat) / 144115188075855872)],
    [((-37026891545409 : Rat) / 144115188075855872), ((74876194842327 : Rat) / 288230376151711744), ((7470495492507 : Rat) / 288230376151711744)],
    [((-4675033182195 : Rat) / 144115188075855872), ((7470495492507 : Rat) / 288230376151711744), ((1138560984729 : Rat) / 144115188075855872)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((89268319321947 : Rat) / 288230376151711744), [((1 : Rat) / 1), ((-8228198121202 : Rat) / 9918702146883), ((-1038896262710 : Rat) / 9918702146883)]⟩,
    ⟨((44448491879083174147397835 : Rat) / 952957083577625972976054697984), [((0 : Rat) / 1), ((1 : Rat) / 1), ((-315175423642095264099011 : Rat) / 14816163959694391382465945)]⟩,
    ⟨((19138064607508953864612474076659789627 : Rat) / 4270468511228149346974500958197799536558080), [((0 : Rat) / 1), ((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 3 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 3 (decodeMatrix matrix) x :=
  check_sound 3 matrix squares checked x

end Werner3CopyCertify.UniformBlock166

namespace Werner3CopyCertify.UniformBlock167
open UniformCert

-- Source tau = [3], block indices = [2, 2, 4]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((60500193826440987 : Rat) / 144115188075855872), ((-35297230701039039 : Rat) / 36028797018963968), ((-3661641779174451 : Rat) / 36028797018963968)],
    [((-35297230701039039 : Rat) / 36028797018963968), ((330248153092667211 : Rat) / 144115188075855872), ((34711078593964995 : Rat) / 144115188075855872)],
    [((-3661641779174451 : Rat) / 36028797018963968), ((34711078593964995 : Rat) / 144115188075855872), ((985044908181339 : Rat) / 36028797018963968)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((60500193826440987 : Rat) / 144115188075855872), [((1 : Rat) / 1), ((-15687658089350684 : Rat) / 6722243758493443), ((-1627396346299756 : Rat) / 6722243758493443)]⟩,
    ⟨((5085038925839614425325343186769 : Rat) / 968777423547030796809361525047296), [((0 : Rat) / 1), ((1 : Rat) / 1), ((396221591041612692444941147761 : Rat) / 565004325093290491702815909641)]⟩,
    ⟨((12636653899793668173175168017716989771451385 : Rat) / 81425704574491572514086786544729593189291261952), [((0 : Rat) / 1), ((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 3 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 3 (decodeMatrix matrix) x :=
  check_sound 3 matrix squares checked x

end Werner3CopyCertify.UniformBlock167

namespace Werner3CopyCertify.UniformBlock175
open UniformCert

-- Source tau = [0, 1], block indices = [0, 0, 0]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((8795919307210199537967 : Rat) / 23529374322514912778645405696)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((8795919307210199537967 : Rat) / 23529374322514912778645405696), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock175

namespace Werner3CopyCertify.UniformBlock176
open UniformCert

-- Source tau = [0, 1], block indices = [0, 0, 1]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((2215183928109455597303 : Rat) / 5882343580628728194661351424)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((2215183928109455597303 : Rat) / 5882343580628728194661351424), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock176

namespace Werner3CopyCertify.UniformBlock177
open UniformCert

-- Source tau = [0, 1], block indices = [0, 0, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((2215183928109455597303 : Rat) / 5882343580628728194661351424)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((2215183928109455597303 : Rat) / 5882343580628728194661351424), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock177

namespace Werner3CopyCertify.UniformBlock178
open UniformCert

-- Source tau = [0, 1], block indices = [0, 0, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((2382777076382064799789 : Rat) / 5882343580628728194661351424)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((2382777076382064799789 : Rat) / 5882343580628728194661351424), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock178

namespace Werner3CopyCertify.UniformBlock180
open UniformCert

-- Source tau = [0, 1], block indices = [0, 0, 5]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((17757352860979169942427 : Rat) / 47058748645029825557290811392), ((-4242235593 : Rat) / 576460752303423488)],
    [((-4242235593 : Rat) / 576460752303423488), ((18197770413645340226395 : Rat) / 47058748645029825557290811392)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((17757352860979169942427 : Rat) / 47058748645029825557290811392), [((1 : Rat) / 1), ((-923494144415032638607 : Rat) / 47352940962611119846472)]⟩,
    ⟨((6891185060083686509389194993582246478975526173 : Rat) / 17826961170899626876725324844247084332817082788872192), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock180

namespace Werner3CopyCertify.UniformBlock181
open UniformCert

-- Source tau = [0, 1], block indices = [0, 1, 1]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((2694151019545288714667 : Rat) / 5882343580628728194661351424)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((2694151019545288714667 : Rat) / 5882343580628728194661351424), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock181

namespace Werner3CopyCertify.UniformBlock182
open UniformCert

-- Source tau = [0, 1], block indices = [0, 1, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((2333498947139914470093 : Rat) / 5882343580628728194661351424)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((2333498947139914470093 : Rat) / 5882343580628728194661351424), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock182

namespace Werner3CopyCertify.UniformBlock183
open UniformCert

-- Source tau = [0, 1], block indices = [0, 1, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((1090654342490381793637 : Rat) / 1470585895157182048665337856)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((1090654342490381793637 : Rat) / 1470585895157182048665337856), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock183

namespace Werner3CopyCertify.UniformBlock185
open UniformCert

-- Source tau = [0, 1], block indices = [0, 1, 5]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((39508999980954068623277 : Rat) / 94117497290059651114581622784), ((-17732169201 : Rat) / 288230376151711744)],
    [((-17732169201 : Rat) / 288230376151711744), ((87147449023896540217487 : Rat) / 188234994580119302229163245568)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((39508999980954068623277 : Rat) / 94117497290059651114581622784), [((1 : Rat) / 1), ((-11580371291911006260597 : Rat) / 79017999961908137246554)]⟩,
    ⟨((6752112124392131559200081717450981639426493389 : Rat) / 14873952794561645444602465207830077486997501663772672), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock185

namespace Werner3CopyCertify.UniformBlock186
open UniformCert

-- Source tau = [0, 1], block indices = [0, 2, 2]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((2694151019545288714667 : Rat) / 5882343580628728194661351424)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((2694151019545288714667 : Rat) / 5882343580628728194661351424), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock186

namespace Werner3CopyCertify.UniformBlock187
open UniformCert

-- Source tau = [0, 1], block indices = [0, 2, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((1090654342490381793637 : Rat) / 1470585895157182048665337856)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((1090654342490381793637 : Rat) / 1470585895157182048665337856), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock187

namespace Werner3CopyCertify.UniformBlock189
open UniformCert

-- Source tau = [0, 1], block indices = [0, 2, 5]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((39508999980954068623277 : Rat) / 94117497290059651114581622784), ((-17732169201 : Rat) / 288230376151711744)],
    [((-17732169201 : Rat) / 288230376151711744), ((87147449023896540217487 : Rat) / 188234994580119302229163245568)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((39508999980954068623277 : Rat) / 94117497290059651114581622784), [((1 : Rat) / 1), ((-11580371291911006260597 : Rat) / 79017999961908137246554)]⟩,
    ⟨((6752112124392131559200081717450981639426493389 : Rat) / 14873952794561645444602465207830077486997501663772672), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock189

namespace Werner3CopyCertify.UniformBlock190
open UniformCert

-- Source tau = [0, 1], block indices = [0, 3, 3]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((10566294762101389518695 : Rat) / 1470585895157182048665337856)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((10566294762101389518695 : Rat) / 1470585895157182048665337856), [((1 : Rat) / 1)]⟩]

theorem checked : check 1 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 1 (decodeMatrix matrix) x :=
  check_sound 1 matrix squares checked x

end Werner3CopyCertify.UniformBlock190

namespace Werner3CopyCertify.UniformBlock192
open UniformCert

-- Source tau = [0, 1], block indices = [0, 3, 5]; matrix includes its margin.
noncomputable def matrix : List (List Rat) :=
  [[((8861139511530893051971 : Rat) / 5882343580628728194661351424), ((-197681332481 : Rat) / 144115188075855872)],
    [((-197681332481 : Rat) / 144115188075855872), ((24506649873791998215113 : Rat) / 11764687161257456389322702848)]]

noncomputable def squares : List EncodedSquare :=
  [⟨((8861139511530893051971 : Rat) / 5882343580628728194661351424), [((1 : Rat) / 1), ((-129100010363119427266757 : Rat) / 141778232184494288831536)]⟩,
    ⟨((11129263291207173147835742810034747371132331495 : Rat) / 13343812383413589238695783934506622850633402075316224), [((0 : Rat) / 1), ((1 : Rat) / 1)]⟩]

theorem checked : check 2 matrix squares = true := by decide +kernel

theorem positive (x : Nat → Rat) : 0 ≤ quadratic 2 (decodeMatrix matrix) x :=
  check_sound 2 matrix squares checked x

end Werner3CopyCertify.UniformBlock192

end

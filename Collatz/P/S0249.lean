import Collatz.S.S0249
import Collatz.Known.Sol.T003
import Collatz.P.S0224
import Collatz.Known.Sol.T004

/-!
# Controlling the accumulated correction up to a first arrival

Redistribute reciprocal costs by a potential depending jointly on the
first four parities and the residue modulo 81. Sum the expected debit
remaining after twelve parities by a binomial recurrence. Everything
after those twelve parities is bounded by the potential inequality.
The parity argument is adapted from S0224 and S0225. The estimate
above 1990656 is 1.298. Below it, a two-step induction and a packed
certificate (as in S0022) give 0.78. Thus H/3 ≤ 2.078/3 < log 2.

In fact we prove more than the stated inequality. On every simple
segment up to the first 1, the endpoints and the length determine
the odd count, and the endpoints and the odd count determine the length.
See pin_odd, pin_time and pin_first below.
-/

namespace Collatz.P.S0249Aux
open Finset Real Loop S0224Aux
noncomputable section

namespace Heavy

def curveV (z : ℝ) := 7*log z+13/12+3/z
def FV (z : ℝ) := if z≤1 then (49/12)*z else curveV z

lemma slopeV : AntitoneOn (fun z : ℝ => curveV z-(49/12)*z) (Set.Ioi 0) := by
  have a (x : ℝ) (h : 0<x) :
      HasDerivAt (fun z : ℝ => curveV z-(49/12)*z)
        (7*x⁻¹ + (0*x-3*1)/x^2 - (49/12)*1) x := by
    exact ((((Real.hasDerivAt_log h.ne').const_mul 7).add_const (13/12)).add
      ((hasDerivAt_const x (3:ℝ)).div (hasDerivAt_id' x) h.ne')).sub
      ((hasDerivAt_id' x).const_mul (49/12))
  apply antitoneOn_of_deriv_nonpos (convex_Ioi (0:ℝ))
    (fun x h => (a x (Set.mem_Ioi.mp h)).continuousAt.continuousWithinAt)
    (fun x h => (a x (Set.mem_Ioi.mp (interior_subset h))).differentiableAt.differentiableWithinAt)
  intro x h
  have u : 0<x := Set.mem_Ioi.mp (interior_subset h)
  rw [(a x u).deriv]
  field_simp
  nlinarith [sq_nonneg (49*x-42)]

lemma branchesV {z : ℝ} (h : 0<z) : FV z ≤ (49/12)*z ∧ FV z ≤ curveV z := by
  have t : curveV 1 = 49/12 := by norm_num [curveV]
  unfold FV
  split
  · next u =>
    have := slopeV (Set.mem_Ioi.mpr h) (Set.mem_Ioi.mpr (show (0:ℝ)<1 by norm_num)) u
    constructor <;> linarith
  · next u =>
    have := slopeV (Set.mem_Ioi.mpr (show (0:ℝ)<1 by norm_num)) (Set.mem_Ioi.mpr h) (le_of_not_ge u)
    constructor <;> linarith

lemma fpV {z : ℝ} (h : 0<z) : 0 ≤ FV z := by
  unfold FV curveV
  split
  · positivity
  · next t =>
    have := Real.log_nonneg (le_of_not_ge t)
    positivity

lemma debitV {z : ℝ} (h : 0<z) :
    G z + (FV (z/2)+FV (3*z/2))/2 ≤ FV z := by
  have x := branchesV (show 0<z/2 by positivity)
  have y := branchesV (show 0<3*z/2 by positivity)
  rcases le_or_gt z 1 with l|l
  · rw [G,max_eq_left (by have := (le_div_iff₀ h).mpr (by simpa using l : 1*z≤1);linarith),
      show FV z=49/12*z by rw [FV,ite_eq_left l]]
    linarith [x.1,y.1]
  · have a : curveV (z/2)+curveV (3*z/2) =
        2*curveV z-14*log 2+7*log 3+2/z := by
      unfold curveV
      rw [log_div h.ne' (by norm_num),log_div (by positivity : (3:ℝ)*z ≠ 0) (by norm_num),
        log_mul (by norm_num) h.ne']
      field_simp
      ring
    rw [G,max_eq_right (by have := (div_le_iff₀ h).mpr (by simpa using l.le : 1≤1*z);linarith),
      show FV z=curveV z by rw [FV,ite_eq_right (not_le.mpr l)]]
    rw [show 2/z = 2*(1/z) by ring] at a
    linarith only [x.2,y.2,a,log_two_gt_d9,log_three_lt_d9]

-- Two 16-bit tables in consecutive blocks of length 81.
def credit (r : ℕ) : ℕ :=
  let block : ℕ := match r / 81 with
    | 0 => 410593025131349004959392085195122572937861992760027446045758206927287796504187730686063079598475602070623870774735327151125935485007141391805822383250400409846432280135421088673588568620438773037800546649760596169267413800598166022086605283875120263689740064205945757265104085002242893317287145801481551674776242248819833549428929999135720482697092357629171683647034577301529644161191247872
    | 1 => 166818437267919454172180909437620586784109293268499952168433177024386908535749429672276745831432979341975103305032912682158767578439700730096524521195625272640646389655638268406814617528770387744019764604277631444827621978910881817484038421577678446127751920926630087517044341732373783510800297939989971318424628908999662073583267810470612571793141968918842735255600371116008786048632094720
    | 2 => 164487060456314624268034385897682315398118456262672213631260705032349119489229847410767311900204775624664749078750040845792722651754376684578371439323627559508842268948120876973409443405688583081402192966099397154935235508742132501193667850788419245204842627897469524793159941285686700724039127530458721396497329480839334995750600177063918540212702006732447810647547610136581426991934930944
    | 3 => 169649394824868170722464574806759778879164083940562192410974311067805460351330818261306593691239131142395087540398064865128426907177848036540916203439762549008132575277280197279752608657069834573775349014891845450509077199074330291952311720960137393093021167256499432117300722830926466754896016977402936205404968569825048709682053234207961504879179919080546550014363205794576830789940150272
    | 4 => 404847846559894256666169352534417597720546368739734828841911725051370257231206109188902157451902177069321591218622099156832012513620211659777518219923341974930152345129954733462382765417270492280011377288633885223870154301440018888007861589561376856368374248355825146256886515161827368591187117208533721536616452067131266239768098172798127554950761792946627353040476481590997675024410607616
    | 5 => 255806257532300066322641714236489722406147078426820904293158815292755220752071825510458340268571204639707592532833899270961923875029753647076382494615558838176129664017914157969551786571612804296525236553505526617762084234722244464937372066310181702343932076866351707949193475416525887483172301731965570972201544716518167943278574198224483879478717542519105553617420646174862401635692445696
    | 6 => 162572000932496374836960141677487259097205550927021359371779491399277754899406222125050956323799427466629908954887324961906331739275649343823756940036661337568865901112037981431336655709593357015019825843177892721073391738606068817792298214957375736177874179798633605529726680670641533772239564664085487546442168076755090916992697383649484819193427273406031126662314461809183025733052334080
    | 7 => 152684465347565200218926433072966363386661775055141018356223987412742728667794779637988338050619664521843826928207766450188424733151434806978634486304619101902607010814201183753476046460380792463019919481166401093505963960291850915130153519481800991886466431571564976746033160865437440064447189149356451892796721936970787894837409071969940261810288126734292916946762701361657579798902079488
    | 8 => 410593025131349004959392085195122572937861992760027446045758206927287796504187730686063079598475602070623870774735327151125935485007141391805822383250400409846432280135421088673588568620438773037800546649760596169267413800598166022086605283875120263689740064205945757265104085002242893317287145801481551674776242248819833549428929999135720482697092357629171683647034577301529644161191247872
    | 9 => 166818437267919454172180909437620586784109293268499952168433177024386908535749429672276745831432979341975103305032912682158767578439700730096524521195625272640646389655638268406814617528770387744019764604277631444827621978910881817484038421577678446127751920926630087517044341732373783510800297939989971318424628908999662073583267810470612571793141968918842735255600371116008786048632094720
    | 10 => 164487060456314624268034385897682315398118456262672213631260705032349119489229847410767311900204775624664749078750040845792722651754376684578371439323627559508842268948120876973409443405688583081402192966099397154935235508742132501193667850788419245204842627897469524793159941285686700724039127530458721396497329480839334995750600177063918540212702006732447810647547610136581426991934930944
    | 11 => 169649394824868170722464574806759778879164083940562192410974311067805460351330818261306593691239131142395087540398064865128426907177848036540916203439762549008132575277280197279752608657069834573775349014891845450509077199074330291952311720960137393093021167256499432117300722830926466754896016977402936205404968569825048709682053234207961504879179919080546550014363205794576830789940150272
    | 12 => 404847846559894256666169352534417597720546368739734828841911725051370257231206109188902157451902177069321591218622099156832012513620211659777518219923341974930152345129954733462382765417270492280011377288633885223870154301440018888007861589561376856368374248355825146256886515161827368591187117208533721536616452067131266239768098172798127554950761792946627353040476481590997675024410607616
    | 13 => 255806257532300066322641714236489722406147078426820904293158815292755220752071825510458340268571204639707592532833899270961923875029753647076382494615558838176129664017914157969551786571612804296525236553505526617762084234722244464937372066310181702343932076866351707949193475416525887483172301731965570972201544716518167943278574198224483879478717542519105553617420646174862401635692445696
    | 14 => 162572000932496374836960141677487259097205550927021359371779491399277754899406222125050956323799427466629908954887324961906331739275649343823756940036661337568865901112037981431336655709593357015019825843177892721073391738606068817792298214957375736177874179798633605529726680670641533772239564664085487546442168076755090916992697383649484819193427273406031126662314461809183025733052334080
    | _ => 152684465347565200218926433072966363386661775055141018356223987412742728667794779637988338050619664521843826928207766450188424733151434806978634486304619101902607010814201183753476046460380792463019919481166401093505963960291850915130153519481800991886466431571564976746033160865437440064447189149356451892796721936970787894837409071969940261810288126734292916946762701361657579798902079488
  (block >>> (16*(r%81))) % 65536

def units (r : ℕ) : ℕ :=
  let block : ℕ := match r / 81 with
    | 0 => 3811498607405868565642302112131536510210971441500039462712329154828984161793543119400428642883011386753020934906765951163625357033705408106859194323533454771991215339518917282690493990730277658410460172839070369973042672671611379539895492262422523363198298660729154696961266264411752568748416751979183436900493431276459612455831750299616766045829546962892616969803541416662487990272
    | 1 => 233949499871666362566095143676097411415278697441400867386767619735650151452547566340303035860869120229914503301026466441513967137985442125982859295682577841253151942732239990015223877151047219802346452668471603155432698437434845759721161861335321262431625774483793637519284738426472150588374193581858560930641888311795053178510158474464917018331830624603057576217209750981603367185821990912
    | 2 => 16343570159597449258646373499086092370842318258319982126838725869881958379014625655147926150023292915807269618478775171518546639898558879854485761422460696633761321049853893577376486028051911986241668150671348409589846392055324489780135605283322775060793901160503791980690679980897391921155248386853080924646518125834200078981181123868274544858943755115442232972525493551104
    | 3 => 59803978390541637128576836977647814687968032640753055332455359485114895541680645398940696151376323507890658798866716071833971091566890971760135958504541332913636274869879063200045398604354133701458806306211101238819057839772193707578650274678739901874783806771871713895985738195042027123261586882834259916598974664311548903810118145956118876196384934071319870356310212503891273706071130112
    | 4 => 3811498607405868565642302110487850754311253834165013567405527764834809718615262929503988830323975151577730832713376483889901838738265482043314424710480527508848168317356228655381951157326159704217716904239214461188399477462323692549615731279353146593923738101365816490129109979570295812498071462263763807942194399682403999464459606183093931393817531396416749417699706934592820150272
    | 5 => 8701031314739437635789031023144534782930460994594260374365927293223017267960324565233545512235927316052046357446842130991592177448638442648612888903936888662396654792203181283200590020997273670421687860244932920407038204674279028595413873266205245609640020528838986180401920924185668488055696846113258780841501502984114523998926122554010919814408117365820442410575480760049625404853452800
    | 6 => 961386479976320546866575013115083239401503526127630267624090662066885902771101752335389748394150651148298421580216873893995266434047406268179888449831682240576792061725285000586528549982951407963291697625641935916660991762114989536587377863506495587507384028027673200636265196754256307761114465684045648960160669569728810192296975208169317709776895848203468666824745287680
    | 7 => 181222915373496516816684980467422443492769499366782691071240383906357557524807950511404967018007094852997070714910758288178932654885943152598622365205181133496630946720577985522911198848271725488015579633042782008495481891897685792128244462119923402399442113699355617782143362253127556820539650318058314331540398317443416542050112958905804748171045842473609743854010168426899803505627758592
    | 8 => 3811498607405868565642302111602349877228228276200862158716652821777317370766501778444277418601961080733721819462485545636742660931446234525000566840434309925021679771533675347332219355350345124381284195768116727959717172020875092593756620499219749181047091172103688630848814711738864353404396229607286484128905583468689488432683007375926954994854373152661548161018424542285397557248
    | 9 => 237779618919302861427900589313476580737310981845431978509504707680687400340180768598456126369599041197751106698577051146233778135327359942149106037064427814169125938802784059690018259645892904062024473136875353703528484127746543039348767901973243767289714365030059999802976672385548104789317471815289810572804670607529658359077330153614585058212312169438582008044511817488233641587400245248
    | 10 => 13829174750428610908597179427244614984508891582526883671052908075827381324845426503365867389669076636798047158144015268758800394611377167829636380134110056737438386261235052174372991397035999328838265617932733183585150506432394329132876237100016277202848473458276496081468190309850970994903278912904395408462777703055506795288428842258014231240759659985079154470863146319872
    | 11 => 237779618919302861428692747362898011228374896180928029193437502528561103914843260866470854816859438101931314144133262903679833867240034951160554738071987298248442429085359776434345780211525726930241617429388071094146216168414673839078269374221720348484940194417255955129279291771572033040391233215133496465951658827048973442698874098926653041613759332638626635004289012162380111557137793024
    | 12 => 3811498614209526731628570578459961803833671469617603371628529705589505511440868467571991357922899699386262109468014777005409028315524455474220204302077750204833552448419992152640264237937775746698054646616281089217161234496826611227571490369894426217383077162971256620239448455489120441176107005854147887579191345995781864793030051138202096912374900026310919832835778520001721073664
    | 13 => 20191388457648934222234496344137790448002570493590771358621945897558756892535825738725186300809544800070655978589094274661258194898586163683351193344497859405328268251401975218287360311360607328030074964109873367512849925077950098890145024784049914518414523769185549707269522153272438043272116483058696477452942685670341158737658799682270610750851062358398886363270030535041624258153283584
    | 14 => 6877610972138293126960987782516007256344826172155977855241902478407588089262260663932664791649131194432626473223276196391373632877017230043956075330609318930542984411695901284324169822291502581578220741242643117253918037366902012818903982943878389913100442959742155913558516184495957558407154315626042304675133640374736496486209321866392094329616153567837580075473806295040
    | _ => 215152774328102457825392974104548607563578443952008722487936251280215146855687799545115259289461923424623649775681564809460835019785613192003211933885593959783350129684251805389169141653491852733026631161526562485508755516065132328762963267788482835359327752430816425215154969139921235725801216237565439949235724600915903099139301494674319416682649502711512776701179774459436204553368764416
  (block >>> (16*(r%81))) % 65536

def levelPrice (w i : ℕ) : ℕ :=
  let n := 3^i * w
  let D := 4096000
  if n ≤ D then 40834*n/D + 1
  else
    let h := (3*n/(2*D)).log2
    48521*h + 70000*n/(D*2^h) + 30000*D/n + 2 - 59166

def rows (k : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec 0 (fun i t => t + f i) k

def bin (i : ℕ) := Nat.factorial 8 / (Nat.factorial i * Nat.factorial (8-i))

lemma rows_sum (k : ℕ) (f : ℕ → ℕ) : rows k f = ∑ i ∈ range k, f i := by
  induction k with
  | zero => rfl
  | succ i ih => rw [sum_range_succ, ← ih]; rfl

def idx (v r : ℕ) := (1216*r+81*v)%1296

def firstFour (v : ℕ) := oddCount T v 4

set_option maxHeartbeats 3500000 in
lemma prices :
    rows 16 (fun v => rows 81 (fun r =>
      let w := units (idx v r)
      w * rows 9 (fun i => bin i * levelPrice w (firstFour v+i)))) ≤
      187 * 2^11 * 3000 * 10000 := by
  decide +kernel

set_option maxHeartbeats 3500000 in
lemma table : ∀ u : Fin 2592,
    let r := u.val % 1296
    credit r ≤ 20000 ∧ units r ≤ 12000 ∧
    (u.val%2 = 0 → credit r ≤ 2*credit ((u.val/2)%1296)) ∧
    (u.val%2 = 1 → u.val%3 ≠ 0 → 3 * (1000 + credit r) + 1 ≤
      2 * credit (((3*u.val+1)/2)%1296) + units r) ∧
    (u.val%3 = 0 → credit r = 0) := by decide +kernel

lemma round_up (m d : ℕ) (hd : 0 < d) : (m:ℝ) / d ≤ ↑(m/d : ℕ) + 1 := by
  apply (div_le_iff₀ (by positivity)).mpr
  have a := Nat.div_add_mod m d
  have b := Nat.mod_lt m hd
  rw [add_mul, one_mul, mul_comm _ (d:ℝ)]
  exact_mod_cast (show m ≤ d*(m/d)+d by omega)

lemma major (w i : ℕ) (hw : 0 < w) :
    FV ((3:ℝ)^i * w / 4096000) ≤ levelPrice w i / (10000:ℝ) := by
  let n := 3^i*w
  let D : ℕ := 4096000
  have hn : 0 < n := by unfold n; positivity
  have hd : 0 < D := by decide
  have R : (0:ℝ) < n := by positivity
  have P : (0:ℝ) < D := by positivity
  have hs : FV ((3:ℝ)^i * w / 4096000) = FV ((n:ℝ) / D) := by
    unfold n D
    push_cast
    rfl
  rw [hs]
  have u := branchesV (div_pos R P)
  unfold levelPrice
  change _ ≤ (↑(if n ≤ D then 40834*n/D + 1 else _) : ℝ) / 10000
  split
  · apply u.1.trans
    have a := round_up (40834*n) D hd
    push_cast at a ⊢
    rw [mul_div_assoc] at a
    linarith
  · let h := (3*n/(2*D)).log2
    apply u.2.trans
    let c := 48521*h + 70000*n/(D*2^h) + 30000*D/n + 2
    have ce : (c:ℝ) ≤ ((↑(c-59166:ℕ)):ℝ) + 59166 := by
      exact_mod_cast (show c ≤ (c-59166)+59166 by omega)
    have a := round_up (70000*n) (D*2^h) (by positivity)
    have b := round_up (30000*D) n hn
    have l : log ((n:ℝ)/D) ≤ (h:ℝ)*0.69315 + n/((D:ℝ)*2^h) - 1 := by
      have d := log_le_sub_one_of_pos (show 0 < (n:ℝ)/D/2^h by positivity)
      rw [log_div (by positivity) (by positivity),log_pow,div_div] at d
      linarith [mul_le_mul_of_nonneg_left (show log 2 ≤ 0.69315 by linarith [log_two_lt_d9])
        (show (0:ℝ) ≤ h by positivity)]
    change curveV ((n:ℝ)/D) ≤ (↑(c-59166:ℕ):ℝ) / 10000
    rw [curveV, div_div_eq_mul_div, mul_div_assoc]
    unfold c at ce ⊢
    push_cast at a b ce ⊢
    rw [mul_div_assoc] at a b
    linarith [show (0:ℝ) ≤ h by positivity]

def W (r : ℕ) : ℝ := (units r:ℝ)/3000
def paidAt (f : ℝ → ℝ) (r : ℕ) (y : ℝ) : ℝ := W r * f (9/20 * W r * y)
def allAt (f : ℝ → ℝ) (v : ℕ) (y : ℝ) : ℝ := ∑ r ∈ range 81, paidAt f (idx v r) y

lemma weight (r : ℕ) : 0 ≤ W r := by unfold W; positivity

lemma value_le (r i : ℕ) :
    paidAt FV r (20/3*3^i/2^12) ≤ (units r:ℝ) * levelPrice (units r) i / (3000 * 10000) := by
  by_cases h : 0 < units r
  · have e : 9/20 * W r * (20/3*3^i/2^12) = (3:ℝ)^i * units r / 4096000 := by
      unfold W; ring
    rw [paidAt,e]
    exact (mul_le_mul_of_nonneg_left (major (units r) i h) (weight r)).trans_eq
      (by unfold W; ring)
  · simp [paidAt,W,show units r = 0 by omega]

lemma both (f : ℝ → ℝ) (x k : ℕ) :
    f (z x (k+1))+f (z (2^k+x) (k+1)) =
    f (z x k/2)+f (3*z x k/2) := by
  have u : oddCount T (2^k+x) (k+1) = oddCount T x k + (T^[k] x%2+1)%2 := by
    simpa only [mul_one,add_comm x] using oddCount_top x k 1
  have e : oddCount T x (k+1) = oddCount T x k + T^[k] x%2 := rfl
  have a : (20:ℝ)/3 * 3^oddCount T x k/2^(k+1) = z x k/2 := by
    unfold z
    rw [pow_succ 2 k]
    ring
  have b : (20:ℝ)/3 * 3^(oddCount T x k+1)/2^(k+1) = 3*z x k/2 := by
    unfold z
    rw [pow_succ 2 k,pow_succ 3]
    ring
  conv_lhs => unfold z
  rw [u,e]
  rcases Nat.mod_two_eq_zero_or_one (T^[k] x) with h|h <;>
    simp only [h, show (0+1)%2=1 by decide,show (1+1)%2=0 by decide,add_zero,a,b]
  exact add_comm ..

lemma pascal (k : ℕ) (f : ℕ → ℝ) :
    ∑ h ∈ range (k+2), ((k+1).choose h:ℝ)*f h =
    ∑ h ∈ range (k+1), (k.choose h:ℝ)*(f h+f (h+1)) := by
  rw [sum_range_succ' _ (k+1)]
  simp only [Nat.choose_succ_succ, Nat.cast_add,add_mul,sum_add_distrib,Nat.choose_zero_right,Nat.succ_eq_add_one,
    Nat.cast_one,one_mul]
  have e : (∑ h ∈ range (k+1), (k.choose (h+1):ℝ)*f (h+1)) + f 0 =
      ∑ h ∈ range (k+1), (k.choose h:ℝ)*f h := by
    have w := sum_range_succ' (fun h => (k.choose h:ℝ)*f h) (k+1)
    rw [sum_range_succ _ (k+1)] at w
    simpa using w.symm
  simp only [mul_add,sum_add_distrib]
  linarith only [e]

def average (f : ℕ → ℝ → ℝ) (k : ℕ) :=
  (∑ x ∈ range (2^k), f (x%16) (z x k))/(2:ℝ)^k

lemma halve (f : ℕ → ℝ → ℝ) {k : ℕ} (hk : 4≤k) :
    average f (k+1) = average (fun v y => (f v (y/2)+f v (3*y/2))/2) k := by
  let g := fun v y => (f v (y/2)+f v (3*y/2))/2
  have v (r : ℕ) (_ : r ∈ range (2^k)) :
      f (r%16) (z r (k+1)) + f ((2^k+r)%16) (z (2^k+r) (k+1)) =
        g (r%16) (z r k) * 2 := by
    have a : 16 ∣ 2^k := pow_dvd_pow 2 hk
    have b : (2^k+r)%16 = r%16 := by omega
    rw [b,both]
    unfold g
    ring
  have w := sum_congr rfl v
  rw [sum_add_distrib,←sum_mul] at w
  unfold average
  rw [pow_succ (2:ℕ),mul_two,sum_range_add,w,pow_succ (2:ℝ)]
  unfold g
  ring

lemma levels (f : ℕ → ℝ → ℝ) (k : ℕ) :
    average f (4+k) =
      (∑ v ∈ range 16, ∑ h ∈ range (k+1),
        (k.choose h:ℝ)*f v (z v 4*3^h/2^k))/2^(4+k) := by
  induction k generalizing f with
  | zero =>
    simp only [average,zero_add,add_zero,pow_zero,mul_one,div_one,sum_range_one,
      Nat.choose_zero_right,Nat.cast_one,one_mul]
    apply congrArg (fun t : ℝ => t/2^4)
    apply sum_congr (show range (2^4) = range 16 by rfl)
    intro v hv
    rw [Nat.mod_eq_of_lt (mem_range.mp hv)]
  | succ k ih =>
    rw [←Nat.add_assoc,halve f (by omega),ih]
    have e (v : ℕ) :
        (∑ h ∈ range (k+1), (k.choose h:ℝ) *
          ((f v (z v 4*3^h/2^k/2)+f v (3*(z v 4*3^h/2^k)/2))/2)) =
        (∑ h ∈ range (k+2), ((k+1).choose h:ℝ) *
          f v (z v 4*3^h/2^(k+1)))/2 := by
      rw [pascal (k:=k) (f:=fun h => f v (z v 4*3^h/2^(k+1))),sum_div]
      apply sum_congr rfl
      intro h _
      rw [pow_succ (2:ℝ) k,pow_succ (3:ℝ) h]
      ring_nf
    simp_rw [e]
    rw [←sum_div,pow_succ (2:ℝ) (4+k)]
    ring

lemma at_level : average (allAt FV) 12 ≤ 187/2 := by
  rw [levels _ 8]
  apply (div_le_iff₀ (by positivity)).mpr
  have a := prices
  simp only [rows_sum,Finset.mul_sum] at a
  have b : (∑ v ∈ range 16, ∑ r ∈ range 81, ∑ i ∈ range 9,
      (units (idx v r):ℝ) * ((bin i:ℝ) * levelPrice (units (idx v r)) (firstFour v+i))) ≤
      187 * 2^11 * 3000 * 10000 := by exact_mod_cast a
  have m (v r i : ℕ) (hi : i ∈ range 9) :
      ((8:ℕ).choose i:ℝ) * paidAt FV r (z v 4 * 3^i/2^8) ≤
        units r * ((bin i:ℝ) * levelPrice (units r) (firstFour v+i)) / (3000*10000) := by
    have t : i ≤ 8 := by have := mem_range.mp hi; omega
    have d : (8:ℕ).choose i = bin i := Nat.choose_eq_factorial_div_factorial t
    have e : z v 4 * 3^i/2^8 = (20:ℝ)/3 * 3^(firstFour v+i) / 2^12 := by
      rw [z, firstFour, pow_add]
      ring
    rw [d,e]
    exact (mul_le_mul_of_nonneg_left (value_le r (firstFour v+i))
      (show 0 ≤ (bin i:ℝ) by positivity)).trans_eq (by ring)
  have u (v : ℕ) :
      (∑ i ∈ range 9, ((8:ℕ).choose i:ℝ)*allAt FV v (z v 4*3^i/2^8)) ≤
        ∑ r ∈ range 81, ∑ i ∈ range 9, (units (idx v r):ℝ) *
          ((bin i:ℝ) * levelPrice (units (idx v r)) (firstFour v+i)) / (3000*10000) := by
    simp only [allAt,Finset.mul_sum]
    rw [sum_comm]
    exact sum_le_sum fun r _ => sum_le_sum fun i hi => m v (idx v r) i hi
  refine le_trans (sum_le_sum (s := range 16) fun v _ => u v) ?_
  simp only [← sum_div]
  linarith

lemma dp (v : ℕ) (x : ℝ) (hx : 0 < x) :
    allAt G v x + (allAt FV v (x/2) + allAt FV v (3*x/2))/2 ≤ allAt FV v x := by
  simp only [allAt, ← sum_add_distrib, sum_div]
  apply sum_le_sum
  intro r _
  rcases (weight (idx v r)).eq_or_lt with e|e
  · simp [paidAt,←e]
  · have h := mul_le_mul_of_nonneg_left
      (debitV (show 0 < 9/20 * W (idx v r) * x by positivity)) e.le
    simp only [paidAt]
    rw [show 9/20 * W (idx v r) * (x/2) = 9/20 * W (idx v r) * x / 2 by ring,
        show 9/20 * W (idx v r) * (3*x/2) = 3 * (9/20 * W (idx v r) * x) / 2 by ring]
    linarith

lemma step {k : ℕ} (hk : 4 ≤ k) :
    average (allAt G) k + average (allAt FV) (k+1) ≤ average (allAt FV) k := by
  rw [halve _ hk,average,average,average,←add_div,←sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun x _ => dp _ (z x k) (zp x k)

lemma tree (K : ℕ) :
    ∑ i ∈ range K, average (allAt G) (12+i) ≤ 187/2 := by
  have a : (∑ i ∈ range K, average (allAt G) (12+i)) + average (allAt FV) (12+K) ≤ 187/2 := by
    induction K with
    | zero => simpa using at_level
    | succ k ih =>
      rw [sum_range_succ,←Nat.add_assoc,add_assoc]
      exact (add_le_add le_rfl (step (by omega))).trans ih
  have b : 0 ≤ average (allAt FV) (12+K) := by
    refine div_nonneg (sum_nonneg fun x _ => ?_) (by positivity)
    apply sum_nonneg
    intro r _
    rcases (weight (idx (x%16) r)).eq_or_lt with u|u
    · simp [paidAt,←u]
    · have := zp x (12+K)
      exact mul_nonneg u.le (fpV (by positivity))
  exact (le_add_of_nonneg_right b).trans a

def block (k x : ℕ) := x / (2^k * 81)
def code (k x : ℕ) := (x % 2^k, x % 81, block k x - 6)
def rowPrice (k : ℕ) (p : ℕ × ℕ × ℕ) :=
  paidAt G (idx (p.1%16) p.2.1) (z p.1 k) / (2:ℝ)^k * (1/((6+p.2.2:ℝ)*81))

lemma same {k x y : ℕ} (a : x%2^k = y%2^k) (b : x%81=y%81)
    (c : block k x = block k y) : x = y := by
  have e := (Nat.modEq_and_modEq_iff_modEq_mul
    ((by decide : Nat.Coprime 2 81).pow_left k) (a:=x) (b:=y)).mp ⟨a,b⟩
  have d : x % (2^k*81) = y % (2^k*81) := e
  have hx := Nat.mod_add_div x (2^k*81)
  unfold block at c
  rw [d,c,Nat.mod_add_div] at hx
  exact hx.symm

lemma row_nonneg (k : ℕ) (p : ℕ × ℕ × ℕ) : 0 ≤ rowPrice k p := by
  unfold rowPrice
  have e : 0 ≤ paidAt G (idx (p.1%16) p.2.1) (z p.1 k) := mul_nonneg (weight _) (gp _)
  positivity

lemma invoice (k : ℕ) :
    ∑ p ∈ range (2^k) ×ˢ (range 81 ×ˢ range 6), rowPrice k p ≤
      91/10000 * average (allAt G) k := by
  let v : ℝ := ∑ j ∈ range 6, 1/((6+j:ℝ)*81)
  have h : v ≤ 91/10000 := by norm_num [v,sum_range_succ]
  have e (x : ℕ) :
      ∑ p ∈ range 81 ×ˢ range 6, rowPrice k (x,p) =
        allAt G (x%16) (z x k) / (2:ℝ)^k * v := by
    rw [sum_product]
    simp only [rowPrice, allAt, v, ←mul_sum, ←sum_mul, ←sum_div]
  have g : 0 ≤ average (allAt G) k := by
    refine div_nonneg (sum_nonneg fun x _ => ?_) (by positivity)
    exact sum_nonneg (fun _ _ => mul_nonneg (weight _) (gp _))
  rw [sum_product]
  simp_rw [e]
  rw [←sum_mul,←sum_div,mul_comm]
  exact mul_le_mul_of_nonneg_right h g

lemma block_le {k x : ℕ} (hx : 486*2^k ≤ x) : 6 ≤ block k x := by
  rw [block,Nat.le_div_iff_mul_le (by positivity)]
  linarith only [hx]

lemma in_shell {k x : ℕ} (hx : 486*2^k ≤ x) (hu : x < 972*2^k) :
    code k x ∈ range (2^k) ×ˢ (range 81 ×ˢ range 6) := by
  have a : block k x < 12 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by linarith only [hu])
  have := block_le hx
  simp only [code,mem_product,mem_range]
  exact ⟨Nat.mod_lt _ (by positivity), Nat.mod_lt _ (by decide), by omega⟩

lemma billed {k x : ℕ} (hk : 4 ≤ k) (hx : 486*2^k ≤ x) :
    paidAt G (x%1296) (z x k) / x ≤ rowPrice k (code k x) := by
  have v : x%2^k%16 = x%16 :=
    Nat.mod_mod_of_dvd _ (show 16 ∣ 2^k from pow_dvd_pow 2 hk)
  have e : idx (x%16) (x%81) = x%1296 := by unfold idx; omega
  have d : (2:ℝ)^k * ((6+((block k x-6:ℕ):ℝ))*81) ≤ x := by
    have p := Nat.div_mul_le_self x (2^k*81)
    have b := block_le hx
    exact_mod_cast (show 2^k*((6+(block k x-6))*81) ≤ x by
      rw [Nat.add_sub_of_le b]; unfold block; nlinarith only [p])
  simp only [rowPrice, code, residue, v, e]
  rw [←div_eq_mul_one_div, div_div]
  exact div_le_div_of_nonneg_left (mul_nonneg (weight _) (gp _)) (by positivity) d

lemma shell {k : ℕ} (hk : 4 ≤ k) {s : Finset ℕ}
    (h : ∀ x ∈ s, 486*2^k ≤ x ∧ x < 972*2^k ∧ x%2=1) :
    ∑ x ∈ s, paidAt G (x%1296) (z x k) / x ≤ 91/10000 * average (allAt G) k := by
  refine le_trans ?_ (invoice k)
  refine charge (code k) (row_nonneg k) (fun x hx => in_shell (h x hx).1 (h x hx).2.1) ?_
    (fun x hx => billed hk (h x hx).1)
  intro x hx y hy e
  simp only [code,Prod.mk.injEq] at e
  have a := block_le (h x hx).1
  have b := block_le (h y hy).1
  exact same e.1 e.2.1 (by omega)

def waitTime (x : ℕ) := Nat.log 2 (x/486)
def whenDue (n i : ℕ) := i + waitTime (T^[i] n)

namespace Clock

def source (n i : ℕ) : ℝ := 2^i * (T^[i] n : ℝ)
def scale (j : ℕ) : ℝ := 972 * 2^j

lemma scale_pos (j : ℕ) : 0 < scale j := by unfold scale; positivity

lemma scale_step (j : ℕ) : scale (j+1) = 2 * scale j := by
  unfold scale
  rw [pow_succ]
  ring

variable {n i j t : ℕ} {s : Finset ℕ}

lemma bounds (hi : 1000000 < T^[i] n) :
    scale (whenDue n i)/2 ≤ source n i ∧ source n i < scale (whenDue n i) := by
  have shell (x : ℕ) (h : 1000000 < x) :
      486 * 2^waitTime x ≤ x ∧ x < 972 * 2^waitTime x := by
    unfold waitTime
    have a := Nat.pow_log_le_self 2 (show x/486 ≠ 0 by omega)
    have b := Nat.lt_pow_succ_log_self (by decide : 1<2) (x/486)
    rw [pow_succ] at b
    omega
  have a : 486 * (2:ℝ)^waitTime (T^[i] n) ≤ T^[i] n := by
    exact_mod_cast (shell _ hi).1
  have b : (T^[i] n : ℝ) < 972 * 2^waitTime (T^[i] n) := by
    exact_mod_cast (shell _ hi).2
  unfold source scale whenDue
  rw [pow_add]
  have p : (0:ℝ) < 2^i := by positivity
  constructor
  · linarith only [mul_le_mul_of_nonneg_left a p.le]
  · linarith only [mul_lt_mul_of_pos_left b p]

lemma triple (odd : T^[i] n % 2 = 1) (l : i < j) : 3 * source n i ≤ source n j := by
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le l
  have a := fall (T (T^[i] n)) d
  rw [←Function.iterate_succ_apply' T i n,←Function.iterate_add_apply,add_comm d,←e,
    Function.iterate_succ_apply'] at a
  have f : 3*T^[i] n ≤ 2^(d+1)*T^[j] n := by
    have := two_T_odd odd
    rw [pow_succ,mul_right_comm]
    omega
  have g : 3*(T^[i] n : ℝ) ≤ 2^(d+1)*(T^[j] n : ℝ) := by exact_mod_cast f
  have eq : (2:ℝ)^j = 2^i * 2^(d+1) := by rw [← pow_add, show j = i+(d+1) by omega]
  unfold source
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_left g (by positivity : (0:ℝ) ≤ 2^i)]

lemma strict (hi : 1000000 < T^[i] n) (hj : 1000000 < T^[j] n)
    (odd : T^[i] n % 2 = 1) (l : i < j) : whenDue n i < whenDue n j := by
  by_contra! he
  have h : scale (whenDue n j) ≤ scale (whenDue n i) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he) (by norm_num)
  linarith only [h,(bounds hi).1,(bounds hj).2,triple odd l,scale_pos (whenDue n i)]

lemma skip {x : ℕ} (hx : 1000000 < x) {g : ℝ} (hg : g ≤ 3/2) :
    g / (x:ℝ) ≤ (1001/1000) * fee x + (g/2) / (T x:ℝ) := by
  have a : 0 < (x:ℝ) := by positivity
  have b : 0 < (T x:ℝ) := by exact_mod_cast T_pos (by omega : 0<x)
  rcases Nat.mod_two_eq_zero_or_one x with e|e
  · have u : 2*(T x:ℝ)=x := by exact_mod_cast two_T_even e
    simp [fee,e]
    field_simp
    linarith only [congrArg (fun z : ℝ => g*z) u]
  · have u : 2*(T x:ℝ)=3*x+1 := by exact_mod_cast two_T_odd e
    have v : (1000000:ℝ) < x := by exact_mod_cast hx
    simp [fee,e]
    field_simp
    linarith only [u,congrArg (fun z : ℝ => g*z) u,v,hg,mul_le_mul_of_nonneg_right hg a.le]

lemma collect {x : ℕ} (hx : 1000000 < x) {g : ℝ} (lo : 1/2 ≤ g) (hi : g ≤ 1) :
    g / (x:ℝ) + 1 / (x:ℝ) ≤ (1001/1000) * fee x + (3*g/2) / (T x:ℝ) := by
  have a : 0 < (x:ℝ) := by positivity
  have b : 0 < (T x:ℝ) := by exact_mod_cast T_pos (by omega : 0<x)
  rcases Nat.mod_two_eq_zero_or_one x with e|e
  · have u : 2*(T x:ℝ)=x := by exact_mod_cast two_T_even e
    simp [fee,e]
    field_simp
    linarith only [u,congrArg (fun z : ℝ => g*z) u,mul_le_mul_of_nonneg_right lo a.le]
  · have u : 2*(T x:ℝ)=3*x+1 := by exact_mod_cast two_T_odd e
    have v : (1000000:ℝ) < x := by exact_mod_cast hx
    simp [fee,e]
    field_simp
    linarith only [u,congrArg (fun z : ℝ => g*z) u,v,hi]

/-- The scaled remainder never exceeds the source of any pending payment.
At a payment we can therefore increase it to that source, then triple it. -/
lemma balance (hs : ∀ i ∈ s, 1000000 < T^[i] n)
    (odd : ∀ i ∈ s, T^[i] n % 2 = 1) (h : ∀ i < t, 1000000 < T^[i] n) :
    ∃ g : ℝ, g ≤ 3/2 ∧ (∀ i ∈ s, t ≤ whenDue n i → g * scale t ≤ source n i) ∧
      (∑ j ∈ range t, if j ∈ s.image (whenDue n) then 1/(T^[j] n : ℝ) else 0) ≤
        (1001/1000)*H n t + g/(T^[t] n : ℝ) := by
  induction t with
  | zero =>
    refine ⟨0,by norm_num,?_,?_⟩
    · intro i _ _
      rw [zero_mul]
      unfold source
      positivity
    · simp [H,mass,odds]
  | succ t ih =>
    obtain ⟨g,hg,pending,total⟩ := ih (fun i hi => h i (by omega))
    have ht := h t (by omega)
    by_cases hit : t ∈ s.image (whenDue n)
    · obtain ⟨i,hi,eq⟩ := mem_image.mp hit
      have b := bounds (hs i hi)
      rw [eq] at b
      let r := source n i / scale t
      have lo : 1/2 ≤ r := (le_div_iff₀ (scale_pos t)).mpr (by linarith only [b.1])
      have up : r ≤ 1 := (div_le_iff₀ (scale_pos t)).mpr (by linarith only [b.2])
      have gr : g ≤ r := (le_div_iff₀ (scale_pos t)).mpr (pending i hi eq.ge)
      refine ⟨3*r/2,by linarith only [up],?_,?_⟩
      · intro k hk hk'
        have lt : i < k := by
          rcases lt_trichotomy i k with l|l|l
          · exact l
          · subst k
            omega
          · have := strict (hs k hk) (hs i hi) (odd k hk) l
            omega
        have er : r * scale t = source n i := div_mul_cancel₀ _ (scale_pos t).ne'
        rw [scale_step]
        linarith only [er,triple (odd i hi) lt]
      · rw [sum_range_succ,ite_eq_left hit,H_step,Function.iterate_succ_apply']
        have v := div_le_div_of_nonneg_right gr (by positivity : 0 ≤ (T^[t] n:ℝ))
        linarith only [total,v,collect ht lo up]
    · refine ⟨g/2,by linarith only [hg],?_,?_⟩
      · intro i hi hi'
        rw [scale_step]
        linarith only [pending i hi (by omega)]
      · rw [sum_range_succ,ite_eq_right hit,H_step,Function.iterate_succ_apply']
        linarith only [total,skip ht hg]

end Clock

theorem exact_clock {n t : ℕ} {s : Finset ℕ} (a : ∀ i ∈ s, i<t)
    (h : ∀ i<t, 1000000 < T^[i] n) (odd : ∀ i ∈ s, T^[i] n % 2=1)
    (u : ∀ i ∈ s, whenDue n i<t) :
    (∑ i ∈ s, 1/(T^[whenDue n i] n:ℝ)) ≤ (1001/1000)*H n t + 1/100000 := by
  cases t with
  | zero =>
    have e : s = ∅ := eq_empty_of_forall_notMem fun i hi => Nat.not_lt_zero i (a i hi)
    norm_num [e,H,mass,odds]
  | succ t =>
    have hs (i) (hi : i ∈ s) := h i (a i hi)
    have inj : Set.InjOn (whenDue n) ↑s := by
      intro i hi j hj eq
      rcases lt_trichotomy i j with l|l|l
      · exact ((Clock.strict (hs i hi) (hs j hj) (odd i hi) l).ne eq).elim
      · exact l
      · exact ((Clock.strict (hs j hj) (hs i hi) (odd j hj) l).ne eq.symm).elim
    have filt : (range (t+1)).filter (fun j => j ∈ s.image (whenDue n)) =
        s.image (whenDue n) := by
      ext j
      rw [mem_filter,mem_range]
      refine ⟨And.right,fun hj => ⟨?_,hj⟩⟩
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact u i hi
    obtain ⟨g,hg,_,total⟩ := Clock.balance hs odd h
    rw [←sum_filter,filt,sum_image inj] at total
    have last : (500000:ℝ) < T^[t+1] n := by
      have v := fall (T^[t] n) 1
      rw [pow_one,Function.iterate_one,←Function.iterate_succ_apply' T t n] at v
      have := h t (by omega)
      exact_mod_cast (show 500000 < T^[t.succ] n by omega)
    refine total.trans (add_le_add le_rfl ?_)
    apply (div_le_iff₀ (by linarith only [last] : 0 < (T^[t+1] n : ℝ))).mpr
    linarith only [hg,last]

def dueWeight (x : ℕ) := paidAt G (x%1296) (z x (waitTime x)) / x
def high (x : ℕ) : Prop := 1990656 < x ∧ x%2=1

lemma bounds {x : ℕ} (h : 1990656 < x) :
    12 ≤ waitTime x ∧ 486*2^waitTime x ≤ x ∧ x < 972*2^waitTime x := by
  unfold waitTime
  have a := Nat.pow_log_le_self 2 (show x/486 ≠ 0 by omega)
  have b := Nat.lt_pow_succ_log_self (by decide : 1<2) (x/486)
  rw [pow_succ] at b
  have t : 12 ≤ Nat.log 2 (x/486) := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  omega

lemma tally {s : Finset ℕ} (h : ∀ x ∈ s, high x) (K : ℕ)
    (u : ∀ x ∈ s, waitTime x < 12+K) :
    ∑ x ∈ s, dueWeight x ≤ 91/10000 * ∑ i ∈ range K, average (allAt G) (12+i) := by
  classical
  induction K generalizing s with
  | zero =>
    have a : s=∅ := eq_empty_of_forall_notMem (fun x hx =>
      (not_lt_of_ge (bounds (h x hx).1).1) (u x hx))
    simp [a]
  | succ k ih =>
    let p := fun x => waitTime x < 12+k
    have l := ih (s:=s.filter p) (fun x hx => h x (mem_filter.mp hx).1)
      (fun x hx => (mem_filter.mp hx).2)
    let t := s.filter (fun x => ¬p x)
    have e (x) (hx : x ∈ t) : waitTime x = 12+k := by
      have := u x (mem_filter.mp hx).1
      have a : ¬waitTime x < 12+k := (mem_filter.mp hx).2
      omega
    have g (x) (hx : x ∈ t) : 486*2^(12+k) ≤ x ∧ x < 972*2^(12+k) ∧ x%2=1 := by
      have a := h x (mem_filter.mp hx).1
      obtain ⟨_,v,w⟩ := bounds a.1
      rw [← e x hx]
      exact ⟨v,w,a.2⟩
    have r : ∑ x ∈ t, dueWeight x ≤ 91/10000*average (allAt G) (12+k) := by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) (shell (by omega) g)
      intro x hx
      rw [dueWeight,e x hx]
    rw [←sum_filter_add_sum_filter_not s p,sum_range_succ,mul_add]
    exact add_le_add l r

theorem unpaid {s : Finset ℕ} (h : ∀ x ∈ s, high x) :
    ∑ x ∈ s, dueWeight x ≤ 851/1000 := by
  let K := ∑ x ∈ s, waitTime x
  have u (x) (hx : x ∈ s) : waitTime x < 12+K := by
    have : waitTime x ≤ K := single_le_sum (f:=waitTime) (fun _ _ => Nat.zero_le _) hx
    omega
  linarith only [tally h K u,tree K]

lemma obligations (x : ℕ) :
    credit (x%1296) ≤ 20000 ∧ units (x%1296) ≤ 12000 ∧
    (x%2 = 0 → credit (x%1296) ≤ 2*credit (T x%1296)) ∧
    (x%2 = 1 → x%3 ≠ 0 → 3 * (1000 + credit (x%1296)) + 1 ≤
      2 * credit (T x%1296) + units (x%1296)) ∧
    (x%3 = 0 → credit (x%1296) = 0) := by
  have a := table ⟨x%2592, Nat.mod_lt _ (by decide)⟩
  simp only [Nat.mod_mod_of_dvd x (show 1296 ∣ 2592 by decide),
    Nat.mod_mod_of_dvd x (show 2 ∣ 2592 by decide),
    Nat.mod_mod_of_dvd x (show 3 ∣ 2592 by decide)] at a
  refine ⟨a.1, a.2.1, fun h => ?_, fun h d => ?_, a.2.2.2.2⟩
  · have := two_T_even h
    rw [show T x%1296 = x%2592/2%1296 by omega]
    exact a.2.2.1 h
  · have := two_T_odd h
    rw [show T x%1296 = (3*(x%2592)+1)/2%1296 by omega]
    exact a.2.2.2.1 h d

def toll (x : ℕ) : ℝ := W (x%1296)/x

lemma single {x : ℕ} (hx : high x) :
    toll x ≤ dueWeight x + (1001/3000) * (1/(T^[waitTime x] x:ℝ)) := by
  let k := waitTime x
  have a : 0 < x := by have := hx.1; omega
  have b : 0 < (T^[k] x:ℝ) := by exact_mod_cast iter_pos a k
  have u : 1000 * 2^k * T^[k] x ≤ 1001 * 3^oddCount T x k * x := by
    have s : 486*2^k ≤ x := (bounds hx.1).2.1
    linarith only [affine x k,Nat.mul_le_mul_left (3^oddCount T x k) s,
      Nat.zero_le (3^oddCount T x k * 2^k)]
  have q : 1000 * (2:ℝ)^k * T^[k] x ≤ 1001 * 3^oddCount T x k * (x:ℝ) := by
    exact_mod_cast u
  have z0 := zp x k
  have e : (1:ℝ)/(9/20*z x k*x) ≤ (1001/3000) * (1/(T^[k] x:ℝ)) := by
    unfold z
    field_simp
    linarith only [q]
  rcases (weight (x%1296)).eq_or_lt with w|w
  · simp only [toll,dueWeight,paidAt,←w,zero_mul,zero_div,zero_add]
    positivity
  have g := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_right 0 (1-1/(9/20 * W (x%1296) * z x k))) w.le)
    (show (0:ℝ) ≤ x by positivity)
  have d : W (x%1296) * (1-1/(9/20 * W (x%1296) * z x k)) / x =
      toll x - 1/(9/20*z x k*x) := by
    unfold toll
    field_simp
  rw [d] at g
  change toll x - 1/(9/20*z x k*x) ≤ dueWeight x at g
  exact (sub_le_iff_le_add.mp g).trans (add_le_add le_rfl e)

variable {n t : ℕ} {s : Finset ℕ}

lemma early (simple : Simple n t) (large : ∀ i<t, 1990656 < T^[i] n) (a : ∀ i ∈ s, i<t)
    (h : ∀ i ∈ s, high (T^[i] n)) (u : ∀ i ∈ s, whenDue n i<t) :
    ∑ i ∈ s, toll (T^[i] n) ≤ 851/1000 + 1001/3000 * (1001/1000*H n t + 1/100000) := by
  let f := fun i => T^[i] n
  have inj : Set.InjOn f ↑s := by
    intro i hi j hj e
    rcases lt_trichotomy i j with l|l|l
    · exact (simple _ _ l (a j hj) e).elim
    · exact l
    · exact (simple _ _ l (a i hi) e.symm).elim
  have v : ∑ i ∈ s, dueWeight (T^[i] n) ≤ 851/1000 := by
    rw [←sum_image (f:=dueWeight) inj]
    exact unpaid (by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact h i hi)
  have m : ∑ i ∈ s, 1/(T^[waitTime (T^[i] n)] (T^[i] n):ℝ) ≤
      1001/1000*H n t + 1/100000 := by
    refine le_trans (le_of_eq (sum_congr rfl ?_))
      (exact_clock a (fun i hi => lt_trans (by decide) (large i hi)) (fun i hi => (h i hi).2) u)
    intro i _
    rw [whenDue,add_comm i,Function.iterate_add_apply]
  have q := sum_le_sum (s:=s) (fun i hi => single (h i hi))
  rw [sum_add_distrib,←mul_sum] at q
  exact q.trans (add_le_add v (mul_le_mul_of_nonneg_left m (by norm_num)))

lemma late (a : ∀ i ∈ s, i<t) (h : ∀ i ∈ s, high (T^[i] n))
    (u : ∀ i ∈ s, t≤whenDue n i) :
    ∑ i ∈ s, toll (T^[i] n) ≤ 4/486 := by
  have z (i) (hi : i ∈ s) : 2^t*486 ≤ 2^i*T^[i] n := by
    have p := (bounds (h i hi).1).2.1
    have b := Nat.pow_le_pow_right (by decide : 0<2) (u i hi)
    rw [whenDue,pow_add] at b
    linarith only [b,Nat.mul_le_mul_left (2^i) p]
  have budget : mass n s ≤ 1/486 := by simpa using paid (by decide : 0<486) a z
  have ub (x : ℕ) : W (x%1296) ≤ 4 := by
    have w : (units (x%1296):ℝ) ≤ 12000 := by
      exact_mod_cast (obligations x).2.1
    unfold W
    linarith
  calc
    _ ≤ ∑ i ∈ s, 4*(1/(T^[i] n:ℝ)) := sum_le_sum fun i _ =>
      (div_le_div_of_nonneg_right (ub _) (by positivity)).trans_eq (by ring)
    _ = 4 * mass n s := by rw [mass,mul_sum]
    _ ≤ _ := by linarith only [budget]

def costs (n t : ℕ) := ∑ i ∈ odds n t, toll (T^[i] n)

lemma cost_bound (simple : Simple n t) (h : ∀ i<t, 1990656 < T^[i] n) :
    costs n t ≤ 851/1000 + 1001/3000 * (1001/1000*H n t + 1/100000) + 4/486 := by
  let p := fun i => whenDue n i < t
  have a (i) (hi : i ∈ odds n t) : i < t := mem_range.mp (mem_filter.mp hi).1
  have b (i) (hi : i ∈ odds n t) : high (T^[i] n) := ⟨h i (a i hi),(mem_filter.mp hi).2⟩
  rw [costs,←sum_filter_add_sum_filter_not (odds n t) p]
  exact add_le_add (early simple h (fun i hi => a i (mem_filter.mp hi).1)
    (fun i hi => b i (mem_filter.mp hi).1) (fun _ hi => (mem_filter.mp hi).2))
    (late (fun i hi => a i (mem_filter.mp hi).1) (fun i hi => b i (mem_filter.mp hi).1)
      (fun _ hi => le_of_not_gt (mem_filter.mp hi).2))

-- If the path starts at a multiple of 3, only its first odd input can
-- be a multiple of 3. The small constant below pays for that input.
def balance (x : ℕ) : ℝ :=
  (credit (x%1296):ℝ) / (1000*x) + if x%3=0 then 0 else 1/1000000

lemma bal_ge (x : ℕ) : 0 ≤ balance x := by
  unfold balance
  split <;> positivity

lemma bal_le {x : ℕ} (h : 900000 ≤ x) : balance x ≤ 1/10000 := by
  have c : (credit (x%1296):ℝ) ≤ 20000 := by exact_mod_cast (obligations x).1
  have x0 : (900000:ℝ) ≤ x := by exact_mod_cast h
  have a : (credit (x%1296):ℝ) / (1000*x) ≤ 1/40000 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  unfold balance
  split <;> linarith

lemma turn {x : ℕ} (h : 1990656 < x) :
    fee x + balance x ≤ (if x%2=1 then toll x else 0) + balance (T x) := by
  have x0 : (1990656:ℝ) < x := by exact_mod_cast h
  have xt : 0 < (T x:ℝ) := by exact_mod_cast T_pos (show 0 < x by omega)
  rcases Nat.mod_two_eq_zero_or_one x with p|p
  · have e := two_T_even p
    have w : (credit (x%1296):ℝ) ≤ 2*credit (T x%1296) := by
      exact_mod_cast (obligations x).2.2.1 p
    have a : (2:ℝ)*T x=x := by exact_mod_cast e
    have b : x%3=0 ↔ T x%3=0 := by omega
    simp only [fee,p,show ¬(0:ℕ)=1 by decide, ite_false, zero_add, balance, b]
    refine add_le_add ?_ le_rfl
    rw [←a]
    field_simp
    linarith
  · have e := two_T_odd p
    have a : (2:ℝ)*T x = 3*x+1 := by exact_mod_cast e
    have b : T x%3≠0 := by omega
    simp only [fee,ite_eq_left p,balance,ite_eq_right b]
    by_cases d : x%3=0
    · have f : credit (x%1296)=0 := (obligations x).2.2.2.2 d
      rw [f, Nat.cast_zero,zero_div,ite_eq_left d]
      have t : 1/(x:ℝ) ≤ 1/1000000 := by
        apply one_div_le_one_div_of_le (by norm_num); linarith
      have u : 0 ≤ toll x := div_nonneg (weight _) (by positivity)
      linarith [div_nonneg (Nat.cast_nonneg (α:=ℝ) (credit (T x%1296))) (by positivity : (0:ℝ) ≤ 1000*T x)]
    have c : 3*(1000+(credit (x%1296):ℝ))+1 ≤ 2*credit (T x%1296)+units (x%1296) := by
      exact_mod_cast (obligations x).2.2.2.1 p d
    have r : (credit (T x%1296):ℝ) ≤ 20000 := by exact_mod_cast (obligations (T x)).1
    rw [ite_eq_right d, ←add_assoc, ←add_assoc, add_le_add_iff_right]
    unfold toll W
    field_simp
    linarith only [mul_le_mul_of_nonneg_right c xt.le, x0, r, a,
      congrArg (fun y => y*(credit (T x%1296):ℝ)) a]

lemma paths (h : ∀ i<t, 1990656 < T^[i] n) :
    H n t + balance n ≤ costs n t + balance (T^[t] n) := by
  induction t with
  | zero => simp [costs,H,mass,odds]
  | succ t ih =>
    have a := ih fun i l => h _ (by omega)
    have u := turn (h t (by omega))
    have d : costs n (t+1) = costs n t + if T^[t] n%2=1 then toll (T^[t] n) else 0 := by
      simp only [costs,odds,sum_filter,sum_range_succ]
    rw [H_step,d,Function.iterate_succ_apply']
    linarith only [a,u]

theorem harmonic (simple : Simple n t) (h : ∀ i<t, 1990656 < T^[i] n) :
    H n t ≤ 1298/1000 := by
  cases t with
  | zero => norm_num [H,mass,odds]
  | succ i =>
    have p := h i (by omega)
    have k : 900000 ≤ T^[i+1] n := by
      rw [Function.iterate_succ_apply']
      rcases Nat.mod_two_eq_zero_or_one (T^[i] n) with e|e
      · have := two_T_even e; omega
      · have := two_T_odd e; omega
    linarith only [paths h,bal_ge n,bal_le k,cost_bound simple h]

end Heavy
end
end Collatz.P.S0249Aux

namespace Collatz.P.S0249Aux
open Collatz.P.S0224Aux

namespace PassLow
open Collatz.Loop

/- The first ten parities handle 960 residue classes modulo 1024 by
   descent. In each remaining class we evaluate 2048 starting values
   in parallel using disjoint 64-bit lanes. The first visit below
   8192 is enough to invoke the final short certificate. -/

private theorem T_even {x : ℕ} (h : x % 2 = 0) : T x = x / 2 := by
  unfold T; rw [ite_eq_left h]

private theorem T_odd {x : ℕ} (h : x % 2 ≠ 0) : T x = (3 * x + 1) / 2 := by
  unfold T; rw [ite_eq_right h]

private theorem T_le_three_halves (x : ℕ) : 2 * T x ≤ 3 * x + 1 := by
  unfold T; split_ifs <;> omega

private theorem land_one_eq_mod_two (x : ℕ) : Nat.land x 1 = x % 2 := by
  have h := Nat.and_two_pow_sub_one_eq_mod x 1
  simp only [Nat.pow_one] at h
  rw [Nat.land_eq]
  exact h

private theorem swarStep1_lane {x : ℕ} (hx : x < 2 ^ 63) :
    ((x + Nat.land x 1) >>> 1) +
      Nat.land x (Nat.land x 1 * 9223372036854775807) = T x := by
  have hmask : (9223372036854775807 : ℕ) = 2 ^ 63 - 1 := by decide
  rw [hmask, land_one_eq_mod_two, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  by_cases hev : x % 2 = 0
  · rw [hev, T_even hev]
    simp [Nat.land_eq]
  · have h1 : x % 2 = 1 := by omega
    rw [h1, T_odd hev, Nat.one_mul, Nat.land_eq, Nat.and_two_pow_sub_one_of_lt_two_pow hx]
    omega

private theorem swarStep1_lane_even_sum (x : ℕ) : 2 ^ 1 ∣ (x + Nat.land x 1) := by
  rw [land_one_eq_mod_two, Nat.pow_one]
  omega

/-- `Pack k f X` means `X` stores the `2^k` lane values `f 0, …, f (2^k - 1)` in 64-bit lanes
    (each `< 2^64`). Every SWAR operation lifts lane-wise by a short induction on `k`. -/
private def Pack : ℕ → (ℕ → ℕ) → ℕ → Prop
  | 0, f, X => X = f 0 ∧ f 0 < 2 ^ 64
  | k + 1, f, X =>
      ∃ lo hi, Pack k f lo ∧ Pack k (fun i => f (i + 2 ^ k)) hi ∧
        X = lo + hi * 2 ^ (64 * 2 ^ k)

private theorem Pack.lt_pow : ∀ {k : ℕ} {f : ℕ → ℕ} {X : ℕ}, Pack k f X → X < 2 ^ (64 * 2 ^ k)
  | 0, _, _, ⟨hX, hlt⟩ => by simpa [hX] using hlt
  | k + 1, _, _, ⟨lo, hi, hlo, hhi, hX⟩ => by
      have h1 := hlo.lt_pow
      have h2 := hhi.lt_pow
      set M := 2 ^ (64 * 2 ^ k)
      have hM2 : M * M = 2 ^ (64 * 2 ^ (k + 1)) := by
        dsimp only [M]
        rw [← Nat.pow_add]
        congr 1
        ring
      have hstep : lo + hi * M < (hi + 1) * M := by
        calc lo + hi * M < M + hi * M := Nat.add_lt_add_right h1 _
          _ = (hi + 1) * M := by ring
      have hle : (hi + 1) * M ≤ M * M := Nat.mul_le_mul_right M h2
      rw [hX, ← hM2]
      exact lt_of_lt_of_le hstep hle

private theorem Pack.lane_lt : ∀ {k : ℕ} {f : ℕ → ℕ} {X : ℕ}, Pack k f X → ∀ i < 2 ^ k, f i < 2 ^ 64
  | 0, _, _, ⟨_, hlt⟩, i, hi => by
      have : i = 0 := by omega
      subst this; exact hlt
  | k + 1, _, _, ⟨_, _, hlo, hhi, _⟩, i, hi => by
      by_cases hlt : i < 2 ^ k
      · exact hlo.lane_lt i hlt
      · have hsub : i - 2 ^ k < 2 ^ k := by rw [Nat.pow_succ] at hi; omega
        have heq : i - 2 ^ k + 2 ^ k = i := by omega
        simpa [heq] using hhi.lane_lt (i - 2 ^ k) hsub

private theorem Pack.congr : ∀ {k : ℕ} {f g : ℕ → ℕ} {X : ℕ},
    Pack k f X → (∀ i < 2 ^ k, f i = g i) → Pack k g X
  | 0, _, _, _, ⟨hX, hlt⟩, hfg => by
      have h0 := hfg 0 (by decide)
      exact ⟨h0 ▸ hX, h0 ▸ hlt⟩
  | k + 1, _, _, _, ⟨lo, hi, hlo, hhi, hX⟩, hfg => by
      refine ⟨lo, hi, hlo.congr fun i hi' => hfg i (lt_of_lt_of_le hi' (by rw [Nat.pow_succ]; omega)),
        hhi.congr fun i hi' => hfg (i + 2 ^ k) (by rw [Nat.pow_succ]; omega), hX⟩

private theorem Pack.add : ∀ {k : ℕ} {f g : ℕ → ℕ} {X Y : ℕ}, Pack k f X → Pack k g Y →
    (∀ i < 2 ^ k, f i + g i < 2 ^ 64) → Pack k (fun i => f i + g i) (X + Y)
  | 0, _, _, _, _, ⟨hX, _⟩, ⟨hY, _⟩, hlt =>
      ⟨by dsimp only; rw [hX, hY], by dsimp only; exact hlt 0 (by decide)⟩
  | k + 1, _, _, _, _, ⟨loX, hiX, hloX, hhiX, hX⟩, ⟨loY, hiY, hloY, hhiY, hY⟩, hlt => by
      refine ⟨loX + loY, hiX + hiY,
        hloX.add hloY fun i hi => hlt i (by rw [Nat.pow_succ]; omega),
        hhiX.add hhiY fun i hi => hlt (i + 2 ^ k) (by rw [Nat.pow_succ]; omega), ?_⟩
      rw [hX, hY]; ring

private theorem Pack.mul_const : ∀ {k : ℕ} {f : ℕ → ℕ} {X c : ℕ}, Pack k f X →
    (∀ i < 2 ^ k, c * f i < 2 ^ 64) → Pack k (fun i => c * f i) (c * X)
  | 0, _, _, _, ⟨hX, _⟩, hlt => ⟨by dsimp only; rw [hX], by dsimp only; exact hlt 0 (by decide)⟩
  | k + 1, _, _, c, ⟨lo, hi, hlo, hhi, hX⟩, hlt => by
      refine ⟨c * lo, c * hi,
        hlo.mul_const fun i hi' => hlt i (by rw [Nat.pow_succ]; omega),
        hhi.mul_const fun i hi' => hlt (i + 2 ^ k) (by rw [Nat.pow_succ]; omega), ?_⟩
      rw [hX]; ring

private theorem Pack.mul_const_right : ∀ {k : ℕ} {f : ℕ → ℕ} {X c : ℕ}, Pack k f X →
    (∀ i < 2 ^ k, f i * c < 2 ^ 64) → Pack k (fun i => f i * c) (X * c)
  | 0, _, _, _, ⟨hX, _⟩, hlt => ⟨by dsimp only; rw [hX], by dsimp only; exact hlt 0 (by decide)⟩
  | k + 1, _, _, c, ⟨lo, hi, hlo, hhi, hX⟩, hlt => by
      refine ⟨lo * c, hi * c,
        hlo.mul_const_right fun i hi' => hlt i (by rw [Nat.pow_succ]; omega),
        hhi.mul_const_right fun i hi' => hlt (i + 2 ^ k) (by rw [Nat.pow_succ]; omega), ?_⟩
      rw [hX]; ring

private theorem land_add_mul_two_pow {sh a1 b1 a2 b2 : ℕ}
    (ha1 : a1 < 2 ^ sh) (ha2 : a2 < 2 ^ sh) :
    Nat.land (a1 + b1 * 2 ^ sh) (a2 + b2 * 2 ^ sh) =
      Nat.land a1 a2 + Nat.land b1 b2 * 2 ^ sh := by
  have ha12 : Nat.land a1 a2 < 2 ^ sh := by rw [Nat.land_eq]; exact Nat.and_lt_two_pow _ ha2
  have h1 : a1 + b1 * 2 ^ sh = 2 ^ sh * b1 + a1 := by ring
  have h2 : a2 + b2 * 2 ^ sh = 2 ^ sh * b2 + a2 := by ring
  have h3 : Nat.land a1 a2 + Nat.land b1 b2 * 2 ^ sh =
      2 ^ sh * Nat.land b1 b2 + Nat.land a1 a2 := by ring
  rw [h1, h2, h3]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.land_eq, Nat.testBit_and, Nat.testBit_two_pow_mul_add b1 ha1,
    Nat.testBit_two_pow_mul_add b2 ha2, Nat.testBit_two_pow_mul_add _ ha12]
  split_ifs <;> rw [Nat.land_eq, Nat.testBit_and]

private theorem Pack.land : ∀ {k : ℕ} {f g : ℕ → ℕ} {X Y : ℕ}, Pack k f X → Pack k g Y →
    Pack k (fun i => Nat.land (f i) (g i)) (Nat.land X Y)
  | 0, _, _, _, _, ⟨hX, _⟩, ⟨hY, hlt⟩ =>
      ⟨by dsimp only; rw [hX, hY], by dsimp only; rw [Nat.land_eq]; exact Nat.and_lt_two_pow _ hlt⟩
  | k + 1, _, _, _, _, ⟨loX, hiX, hloX, hhiX, hX⟩, ⟨loY, hiY, hloY, hhiY, hY⟩ => by
      refine ⟨Nat.land loX loY, Nat.land hiX hiY, hloX.land hloY, hhiX.land hhiY, ?_⟩
      rw [hX, hY]
      exact land_add_mul_two_pow hloX.lt_pow hloY.lt_pow

private theorem Pack.dvd_two_pow : ∀ {k : ℕ} {f : ℕ → ℕ} {X s : ℕ}, Pack k f X → s ≤ 64 →
    (∀ i < 2 ^ k, 2 ^ s ∣ f i) → 2 ^ s ∣ X
  | 0, _, _, _, ⟨hX, _⟩, _, hdvd => hX ▸ hdvd 0 (by decide)
  | k + 1, _, _, s, ⟨lo, hi, hlo, _, hX⟩, hs, hdvd => by
      rw [hX]
      have hlo_dvd : 2 ^ s ∣ lo :=
        hlo.dvd_two_pow hs fun i hi' => hdvd i (by rw [Nat.pow_succ]; omega)
      have hpow_le : s ≤ 64 * 2 ^ k := by
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        nlinarith
      have hM_dvd : 2 ^ s ∣ 2 ^ (64 * 2 ^ k) := Nat.pow_dvd_pow 2 hpow_le
      exact Nat.dvd_add hlo_dvd (dvd_mul_of_dvd_right hM_dvd hi)

private theorem Pack.shiftRight_exact : ∀ {k : ℕ} {f : ℕ → ℕ} {X s : ℕ}, Pack k f X → s ≤ 64 →
    (∀ i < 2 ^ k, 2 ^ s ∣ f i) → Pack k (fun i => f i >>> s) (X >>> s)
  | 0, _, _, s, ⟨hX, hlt⟩, _, _ =>
      ⟨by dsimp only; rw [hX], by dsimp only; exact lt_of_le_of_lt (Nat.shiftRight_le _ _) hlt⟩
  | k + 1, _, _, s, ⟨lo, hi, hlo, hhi, hX⟩, hs, hdvd => by
      have hhi_dvd : 2 ^ s ∣ hi :=
        hhi.dvd_two_pow hs fun i hi' => hdvd (i + 2 ^ k) (by rw [Nat.pow_succ]; omega)
      obtain ⟨q, hq⟩ := hhi_dvd
      have hhi_sr : hi >>> s = q := by
        rw [Nat.shiftRight_eq_div_pow, hq, Nat.mul_div_right q (Nat.two_pow_pos s)]
      refine ⟨lo >>> s, hi >>> s,
        hlo.shiftRight_exact hs fun i hi' => hdvd i (by rw [Nat.pow_succ]; omega),
        hhi.shiftRight_exact hs fun i hi' => hdvd (i + 2 ^ k) (by rw [Nat.pow_succ]; omega), ?_⟩
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hhi_sr, hX, hq]
      have hrew : lo + 2 ^ s * q * 2 ^ (64 * 2 ^ k) = lo + (q * 2 ^ (64 * 2 ^ k)) * 2 ^ s := by ring
      rw [hrew, Nat.add_mul_div_right _ _ (Nat.two_pow_pos s)]

private theorem Pack.eq_zero_iff : ∀ {k : ℕ} {f : ℕ → ℕ} {X : ℕ},
    Pack k f X → (X = 0 ↔ ∀ i < 2 ^ k, f i = 0)
  | 0, _, _, ⟨hX, _⟩ =>
      ⟨fun h i hi => by
         have hi0 : i = 0 := by omega
         subst hi0; rw [← hX]; exact h,
       fun h => by rw [hX]; exact h 0 (by decide)⟩
  | k + 1, _, _, ⟨lo, hi, hlo, hhi, hX⟩ => by
      have hM : 0 < 2 ^ (64 * 2 ^ k) := Nat.two_pow_pos _
      have hiff : lo + hi * 2 ^ (64 * 2 ^ k) = 0 ↔ lo = 0 ∧ hi = 0 := by
        constructor
        · intro h
          have hlo0 : lo = 0 := by omega
          have hhiM : hi * 2 ^ (64 * 2 ^ k) = 0 := by omega
          exact ⟨hlo0, (Nat.mul_eq_zero.mp hhiM).resolve_right hM.ne'⟩
        · rintro ⟨rfl, rfl⟩; simp
      rw [hX, hiff, hlo.eq_zero_iff, hhi.eq_zero_iff]
      constructor
      · intro ⟨h1, h2⟩ i hi'
        by_cases hlt : i < 2 ^ k
        · exact h1 i hlt
        · have heq : i - 2 ^ k + 2 ^ k = i := by omega
          simpa [heq] using h2 (i - 2 ^ k) (by rw [Nat.pow_succ] at hi'; omega)
      · intro h
        exact ⟨fun i hi' => h i (by rw [Nat.pow_succ]; omega),
               fun i hi' => h (i + 2 ^ k) (by rw [Nat.pow_succ]; omega)⟩

/-- One doubling step for `(ones_k, ramp_k, 64 * 2^k) ↦ (ones_{k+1}, ramp_{k+1}, 64 * 2^{k+1})`. -/
private def stepTbl (k : ℕ) (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let o := t.1
  let r := t.2.1
  let sh := t.2.2
  (o + (o <<< sh), r + ((r + ((1 <<< k) * o)) <<< sh), sh + sh)

private theorem stepTbl_sound {k : ℕ} {t : ℕ × ℕ × ℕ} (hk : k + 1 ≤ 63)
    (hsh : t.2.2 = 64 * 2 ^ k) (ho : Pack k (fun _ => 1) t.1) (hr : Pack k (fun i => i) t.2.1) :
    let t' := stepTbl k t
    t'.2.2 = 64 * 2 ^ (k + 1) ∧ Pack (k + 1) (fun _ => 1) t'.1 ∧ Pack (k + 1) (fun i => i) t'.2.1 := by
  dsimp only [stepTbl]
  set o := t.1
  set r := t.2.1
  set sh := t.2.2
  have hsh' : sh + sh = 64 * 2 ^ (k + 1) := by rw [hsh, Nat.pow_succ]; ring
  have ho' : Pack (k + 1) (fun _ => 1) (o + (o <<< sh)) :=
    ⟨o, o, ho, ho, by rw [Nat.shiftLeft_eq, hsh]⟩
  have h1sh : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have h2k_lt : 2 ^ (k + 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hmul : Pack k (fun _ => 2 ^ k) ((1 <<< k) * o) := by
    rw [h1sh]
    exact (ho.mul_const fun _ _ => by rw [Nat.mul_one]; rw [Nat.pow_succ] at h2k_lt; omega).congr
      fun _ _ => Nat.mul_one _
  have hrhi : Pack k (fun i => i + 2 ^ k) (r + (1 <<< k) * o) :=
    hr.add hmul fun i hi => by rw [Nat.pow_succ] at h2k_lt; omega
  have hr' : Pack (k + 1) (fun i => i) (r + ((r + (1 <<< k) * o) <<< sh)) :=
    ⟨r, r + (1 <<< k) * o, hr, hrhi, by rw [Nat.shiftLeft_eq, hsh]⟩
  exact ⟨hsh', ho', hr'⟩

/-- Computes `(ones_k, ramp_k, 64 * 2^k)` in `k` doublings (zero `Nat.pow`, zero `Nat.div`). -/
private def mkTables : ℕ → ℕ × ℕ × ℕ
  | 0 => (1, 0, 64)
  | k + 1 => stepTbl k (mkTables k)

private theorem mkTables_sound : ∀ k, k ≤ 63 →
    let t := mkTables k
    t.2.2 = 64 * 2 ^ k ∧ Pack k (fun _ => 1) t.1 ∧ Pack k (fun i => i) t.2.1
  | 0, _ => ⟨rfl, ⟨rfl, by decide⟩, ⟨rfl, by decide⟩⟩
  | k + 1, hk => by
      obtain ⟨hsh, ho, hr⟩ := mkTables_sound k (by omega)
      exact stepTbl_sound hk hsh ho hr

@[inline] private def swarStep1 (mo X : ℕ) : ℕ :=
  let ob := Nat.land X mo
  let xo := Nat.land X (ob * 9223372036854775807)
  ((X + ob) >>> 1) + xo

private theorem swarStep1_sound {k mo X : ℕ} {xFn : ℕ → ℕ}
    (hmo : Pack k (fun _ => 1) mo) (hX : Pack k xFn X)
    (hlt : ∀ i < 2 ^ k, xFn i < 2 ^ 63) :
    Pack k (fun i => T (xFn i)) (swarStep1 mo X) := by
  dsimp only [swarStep1]
  have hob : Pack k (fun i => Nat.land (xFn i) 1) (Nat.land X mo) := hX.land hmo
  have hob_le1 : ∀ i < 2 ^ k, Nat.land (xFn i) 1 ≤ 1 := fun i _ => by
    rw [land_one_eq_mod_two]; omega
  have hmask : Pack k (fun i => Nat.land (xFn i) 1 * 9223372036854775807)
      (Nat.land X mo * 9223372036854775807) :=
    hob.mul_const_right fun i hi => by
      have h1 := hob_le1 i hi
      have hlt64 : 9223372036854775807 < 2 ^ 64 := by decide
      calc Nat.land (xFn i) 1 * 9223372036854775807
          ≤ 1 * 9223372036854775807 := Nat.mul_le_mul_right _ h1
        _ < 2 ^ 64 := by omega
  have hxo : Pack k (fun i => Nat.land (xFn i) (Nat.land (xFn i) 1 * 9223372036854775807))
      (Nat.land X (Nat.land X mo * 9223372036854775807)) := hX.land hmask
  have hsum : Pack k (fun i => xFn i + Nat.land (xFn i) 1) (X + Nat.land X mo) :=
    hX.add hob fun i hi => by have := hlt i hi; have := hob_le1 i hi; omega
  have hhalf : Pack k (fun i => (xFn i + Nat.land (xFn i) 1) >>> 1) ((X + Nat.land X mo) >>> 1) :=
    hsum.shiftRight_exact (by decide) fun i _ => swarStep1_lane_even_sum (xFn i)
  have hadd : Pack k (fun i => ((xFn i + Nat.land (xFn i) 1) >>> 1) +
        Nat.land (xFn i) (Nat.land (xFn i) 1 * 9223372036854775807))
      (((X + Nat.land X mo) >>> 1) + Nat.land X (Nat.land X mo * 9223372036854775807)) :=
    hhalf.add hxo fun i hi => by
      rw [swarStep1_lane (hlt i hi)]
      have := T_le_three_halves (xFn i)
      have := hlt i hi
      omega
  exact hadd.congr fun i hi => swarStep1_lane (hlt i hi)

private theorem mask_bound {k o X M s : ℕ} {f : ℕ → ℕ}
    (ho : Pack k (fun _ => 1) o) (hX : Pack k f X)
    (hM : M < 2^64) (hs : M ||| (2^s - 1) = 2^64 - 1)
    (hm : Nat.land X (M*o) = 0) (i : ℕ) (hi : i < 2^k) : f i < 2^s := by
  have mask : Pack k (fun _ => M) (M*o) :=
    (ho.mul_const (c := M) fun _ _ => by simpa using hM).congr fun _ _ => Nat.mul_one M
  have hz := (hX.land mask).eq_zero_iff.mp hm i hi
  rw [Nat.land_eq] at hz
  have v := Nat.and_two_pow_sub_one_of_lt_two_pow (hX.lane_lt i hi)
  rw [← hs, Nat.and_or_distrib_left, hz, Nat.zero_or, Nat.and_two_pow_sub_one_eq_mod] at v
  exact v ▸ Nat.mod_lt (f i) (Nat.two_pow_pos s)

private def steps (o X : ℕ) : ℕ → ℕ
  | 0 => X
  | j+1 => swarStep1 o (steps o X j)

private lemma grow {x : ℕ} (h : x < 2^45) (j : ℕ) : T^[j] x < 2^(45+j) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← Nat.add_assoc, pow_succ]
    have := T_le_three_halves (T^[j] x)
    omega

private lemma steps_sound {k o X : ℕ} {f : ℕ → ℕ}
    (ho : Pack k (fun _ => 1) o) (hX : Pack k f X)
    (hb : ∀ i < 2^k, f i < 2^45) {j : ℕ} (hj : j ≤ 16) :
    Pack k (fun i => T^[j] (f i)) (steps o X j) := by
  induction j with
  | zero => exact hX
  | succ j ih =>
    have h := swarStep1_sound ho (ih (by omega)) fun i hi =>
      lt_of_lt_of_le (grow (hb i hi) j) (Nat.pow_le_pow_right (by decide) (by omega))
    exact h.congr fun i _ => (Function.iterate_succ_apply' T j (f i)).symm

private def verify (o hi lo : ℕ) : ℕ → ℕ → Bool
  | 0, X => Nat.land X lo == 0
  | j+1, X => Nat.land X hi == 0 && verify o hi lo j (steps o X 16)

private lemma verify_sound {k o X : ℕ} {f : ℕ → ℕ} {j : ℕ}
    (ho : Pack k (fun _ => 1) o) (hX : Pack k f X)
    (ok : verify o ((2^64 - 2^45)*o) ((2^64 - 2^12)*o) j X = true) :
    ∀ i < 2^k, T^[16*j] (f i) < 4096 := by
  induction j generalizing f X with
  | zero =>
    rw [verify, beq_iff_eq] at ok
    exact mask_bound (s := 12) ho hX (by decide) (by decide) ok
  | succ j ih =>
    rw [verify, Bool.and_eq_true, beq_iff_eq] at ok
    have hb : ∀ i < 2^k, f i < 2^45 :=
      mask_bound (s := 45) ho hX (by decide) (by decide) ok.1
    intro i hi
    rw [Nat.mul_succ, Function.iterate_add_apply]
    exact ih (steps_sound ho hX hb le_rfl) ok.2 i hi

private def hard (i : ℕ) : ℕ :=
  (4562423145173739326730761801482015618702951054424673952411810667183578160506744460057207336821680646654790406802940472985515140572684815904487739323866622839006423603072599167079915641109511195 >>> (10*i)) % 1024

private lemma hard_lt (i : ℕ) : hard i < 1024 := Nat.mod_lt _ (by decide)

/- Decode a proposed first drop or an index into the table of the
64 remaining classes. Both claims are checked below. -/
private def tag10 (r : ℕ) : ℕ :=
  (3508142598183936001404845518394792717999828337482460189812651294304990723760089818310926674754277922982457080555709155000872480429238211546303425831252446241639985302965798213339834986823145925585683463522454867992857297331458166393184362582672317410535674949698611601916579721640947973010254781422578376296012784840245157735936338898300201099025937030034333844601624443926731825663550945947457930274439203915820418117473194955362665592239632460402984390038224935554971515214137920137149808102479689588761334610704580181097920572959437240848970761772311500715153772559776826845286566569807802611126250531870090861635032358208162812720518909261606629777876130230292350194318114097179474870658586554339886937124233652090419647457967556271758277066824375784993377314173727842925166612153860410860199655787506311528137793405749072647757819658834295424693567147737331777119101490781228266728586352968638973914312321676548069506708427679009992942022985076510136624843729710637067993721954550602424809506827710964103390416342949633916857507996336885646929503549157006239146617207768910179318196807300378651365368574570593918747982520387691790688849369084506856148349810064716093208931345598032801428773116649364086251408308242285426672825891153985605311990688856825111918588430505538491743390357885469580099975420516111492293806795996613199292451930272979782196202214042118727192207595686812352346534934405235499753882248542168669555002147166741027612526305407997072464887108770526466215748604054987015569047975419203848859431261924415054065832243212793606757869025620779004382061680266252619800569658532294267271602248360629533235974852700252487801369363392153903194289044760153303056661995137456661435068760472935952703666262168106500181470059880868717530702899044161705827742738881744412609479669746881755689234034942751549564448032790705417335475072993254631553706962881059448026560620812245933106519638065176311513279786440698635662935751241615321317530421998040151508322675614719373492762434623926643561496672784310189432693250680542630139867855915667809613055598755704917463517264945437497860408570950377399956658857299171776190399744601667890095955730514177 >>> (7*r)) % 128

set_option maxHeartbeats 3500000 in
private theorem cases10 : ∀ r : Fin 1024, let d := tag10 r.val
    (d ≤ 10 ∧ 3^oddCount T r.val d < 2^d) ∨
    (d-11 < 64 ∧ hard (d-11) = r.val) := by decide +kernel

private lemma options (m : ℕ) :
    (∃ d, d ≤ 10 ∧ 3^oddCount T m d < 2^d) ∨
    (∃ i : Fin 64, hard i.val = m % 1024) := by
  rcases cases10 ⟨m % 1024, Nat.mod_lt _ (by decide)⟩ with ⟨hd,hg⟩ | ⟨hd,hg⟩
  · left
    have e := (T002_part1 10 (m%1024) m).mpr (Nat.mod_mod ..)
    let d := tag10 (m%1024)
    have eq : oddCount T (m%1024) d = oddCount T m d :=
      oddCount_congr _ (fun i hi => e i (hi.trans_le hd))
    exact ⟨d,hd,by rw [←eq]; exact hg⟩
  · exact Or.inr ⟨⟨_,hd⟩,hg⟩

private lemma ratio10 : ∀ a d : Fin 11, 3^a.val < 2^d.val →
    256 * 3^a.val ≤ 243 * 2^d.val := by decide +kernel

private theorem offset (m d : ℕ)
    (before : ∀ i, i < d → 2^i ≤ 3^oddCount T m i) :
    2^d * T^[d] m ≤ 3^oddCount T m d * (m+d) := by
  induction d with
  | zero => simp [oddCount]
  | succ d ih =>
    have a := ih (fun i hi => before i (by omega))
    have b := before d (by omega)
    rw [oddCount,Function.iterate_succ_apply',pow_succ]
    rcases Nat.mod_two_eq_zero_or_one (T^[d] m) with h|h
    · rw [h,add_zero]
      linarith only [a,congrArg (fun z => 2^d*z) (two_T_even h),
        Nat.zero_le (3^oddCount T m d)]
    · rw [h,pow_succ]
      linarith only [a,b,congrArg (fun z => 2^d*z) (two_T_odd h),
        Nat.zero_le (3^oddCount T m d)]

private lemma descent {m : ℕ} (hm : 8192 ≤ m)
    (short : ∃ d, d ≤ 10 ∧ 3^oddCount T m d < 2^d) :
    ∃ d, d ≤ 10 ∧ T^[d] m < m ∧ 210*T^[d] m ≤ 200*m ∧
      (∀ i, i < d → m ≤ T^[i] m) := by
  let d := Nat.find short
  have spec : d ≤ 10 ∧ 3^oddCount T m d < 2^d := Nat.find_spec short
  have before (i) (hi : i < d) : 2^i ≤ 3^oddCount T m i :=
    le_of_not_gt (fun e => Nat.find_min short hi ⟨by omega,e⟩)
  have ol : ∀ i, oddCount T m i ≤ i := by
    intro i
    induction i with
    | zero => exact le_rfl
    | succ i ih => rw [oddCount]; omega
  have lim := ratio10 ⟨oddCount T m d, by have := ol d; omega⟩ ⟨d,by omega⟩ spec.2
  have save : 210*T^[d] m ≤ 200*m := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 256 * 2^d by positivity)
    have w : 256 * 3^oddCount T m d ≤ 243 * 2^d := lim
    have v : 210 * 243 * (m+d) ≤ 256 * 200 * m := by omega
    linarith only [offset m d before, Nat.mul_le_mul_right (m+d) w,
      Nat.mul_le_mul_left (2^d) v]
  refine ⟨d,spec.1,by omega,save,?_⟩
  intro i hi
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^i by positivity)
  rw [T003_affine]
  exact (Nat.mul_le_mul_right _ (before i hi)).trans (Nat.le_add_right _ _)

private def checkBlock (b : ℕ) :=
  let t := mkTables 11
  let o := t.1
  verify o ((2^64 - 2^45)*o) ((2^64 - 2^12)*o) 18 ((hard b)*o + 1024*t.2.1)

set_option maxHeartbeats 1500000 in
private theorem checkBlock_ok (b : Fin 64) : checkBlock b.val = true := by
  fin_cases b <;> decide +kernel

private lemma arrives (m : ℕ) (hu : m ≤ 1990656) (b : Fin 64) (he : hard b.val = m % 1024) :
    T^[288] m < 4096 := by
  let t := mkTables 11
  obtain ⟨_, ho, hr⟩ := mkTables_sound 11 (by decide)
  have hb := hard_lt b.val
  have h1 : Pack 11 (fun _ => hard b.val) ((hard b.val)*t.1) :=
    (ho.mul_const (c := hard b.val) fun _ _ => by omega).congr fun _ _ => Nat.mul_one _
  have h2 : Pack 11 (fun i => 1024*i) (1024*t.2.1) :=
    hr.mul_const fun i hi => by omega
  have h3 := h1.add h2 fun i hi => by omega
  have h4 := verify_sound ho h3 (checkBlock_ok b) (m / 1024) (by omega)
  have e : hard b.val + 1024*(m / 1024) = m := by
    rw [he, Nat.mod_add_div]
  rw [e] at h4
  exact h4

private lemma front (m t : ℕ) : H m (t+1) = fee m + H (T m) t := by
  induction t with
  | zero => rw [H_step]; simp [H, mass, odds]
  | succ t ih =>
    rw [H_step, ih, H_step (T m), Function.iterate_succ_apply, add_assoc]

private lemma tailAbove {m t : ℕ} (h : Above m (t+1)) : Above (T m) t :=
  fun i hi => by
    rw [← Function.iterate_succ_apply]
    exact h (i+1) (by omega)

/- Charge only the odd steps, rounding each charge upwards in units of
   1/100000. A depleted fuel supply costs the entire budget, so a successful
   certificate needs no separate stopping-time assumption. -/
private def charge : ℕ → ℕ → ℕ
  | 0, _ => 100000
  | k+1, x => if x ≤ 1 then 0 else
      if x % 2 = 0 then charge k (x/2)
      else 100000/x + 1 + charge k ((3*x+1)/2)

private lemma charge_sound (k x t : ℕ) (ha : Above x t)
    (hc : charge k x < 100000) : 100000 * H x t ≤ charge k x := by
  induction k generalizing x t with
  | zero => simp [charge] at hc
  | succ k ih =>
    cases t with
    | zero => simp [H, mass, odds]
    | succ t =>
      have hx : 1 < x := ha 0 (by omega)
      have ht := tailAbove ha
      rw [front]
      rw [charge, ite_eq_right hx.not_ge] at hc ⊢
      by_cases he : x % 2 = 0
      · rw [ite_eq_left he, ← T_even he] at hc ⊢
        simpa [fee, he] using ih (T x) t ht hc
      · rw [ite_eq_right he, ← T_odd he] at hc ⊢
        have hv := ih (T x) t ht (lt_of_le_of_lt (Nat.le_add_left _ _) hc)
        have hx' : 0 < (x : ℝ) := by positivity
        have hi : 100000 / (x : ℝ) ≤ ((100000 / x + 1 : ℕ) : ℝ) := by
          apply (div_le_iff₀' hx').mpr
          exact_mod_cast (Nat.lt_mul_div_succ 100000 (show 0 < x by omega)).le
        rw [fee, ite_eq_left (show x % 2 = 1 by omega), mul_add, ← mul_div_assoc, mul_one,
          Nat.cast_add]
        exact add_le_add hi hv

private def scan : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, x => charge 240 x ≤ 69100 && scan k (x+2)

private lemma scan_sound {k x : ℕ} (ok : scan k x = true) (i : ℕ) (hi : i < k) :
    charge 240 (x + 2*i) ≤ 69100 := by
  induction k generalizing x i with
  | zero => omega
  | succ k ih =>
    rw [scan, Bool.and_eq_true, decide_eq_true_eq] at ok
    cases i with
    | zero => simpa using ok.1
    | succ i =>
      rw [show x + 2*(i+1) = x+2+2*i by omega]
      exact ih ok.2 i (by omega)

private theorem scan_ok (b : Fin 8) : scan 512 (1 + 1024 * b.val) = true := by
  fin_cases b <;> decide +kernel

private theorem tiny (m t : ℕ) (hm : 0 < m) (hu : m < 8192) (ha : Above m t) :
    H m t ≤ (691:ℝ)/1000 := by
  induction t generalizing m with
  | zero => norm_num [H, mass, odds]
  | succ t ih =>
    by_cases he : m % 2 = 0
    · rw [front, fee, ite_eq_right (by omega), zero_add]
      exact ih (T m) (T_pos hm) (by rw [T_even he]; omega) (tailAbove ha)
    · let b : Fin 8 := ⟨m / 1024, by omega⟩
      have hc := scan_sound (scan_ok b) (m / 2 % 512) (by omega)
      have e : 1 + 1024 * b.val + 2 * (m / 2 % 512) = m := by
        dsimp [b]
        omega
      rw [e] at hc
      have v := charge_sound 240 m (t+1) ha (by omega)
      have w : (charge 240 m : ℝ) ≤ 69100 := by exact_mod_cast hc
      linarith only [v, w]

private theorem short (m t j : ℕ) (hm : 0 < m) (hj : T^[j] m < 8192) (ha : Above m t) :
    H m t ≤ (691:ℝ)/1000 + j/8192 := by
  induction j generalizing m t with
  | zero => simpa using tiny m t hm hj ha
  | succ j ih =>
    by_cases h : m < 8192
    · exact (tiny m t hm h ha).trans (le_add_of_nonneg_right (by positivity))
    cases t with
    | zero => simp only [H, mass, odds, Finset.range_zero, Finset.filter_empty,
        Finset.sum_empty]; positivity
    | succ t =>
      rw [Function.iterate_succ_apply] at hj
      have hv := ih (T m) t (T_pos hm) hj (tailAbove ha)
      have hf : fee m ≤ (1:ℝ)/8192 := by
        unfold fee
        split
        · exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast le_of_not_gt h)
        · norm_num
      rw [front, Nat.cast_succ]
      linarith only [hf, hv]

/- The reserve pays for the first ten steps when the coefficient
falls within them. At such a first drop T^d m ≤ (20/21)m and every
earlier state is at least m, so 200/m increases by at least 10/m. -/
private theorem reserve (m u : ℕ) (hl : 8192 ≤ m) (hu : m ≤ 1990656) (ha : Above m u) :
    H m u + 200 / (m : ℝ) ≤ (78 : ℝ) / 100 := by
  induction m using Nat.strong_induction_on generalizing u with
  | _ m ih =>
    have hm : 0 < m := by omega
    have cap : 200 / (m : ℝ) ≤ 200 / 8192 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hl)
    rcases options m with h | ⟨b,hb⟩
    · obtain ⟨d,hd,drop,save,prior⟩ := descent hl h
      have a : H m d ≤ (10:ℝ) / m := by
        unfold H mass odds
        calc
          _ ≤ ∑ _i ∈ (Finset.range d).filter (fun i => T^[i] m % 2 = 1), (1:ℝ)/m := by
            exact Finset.sum_le_sum fun i hi => one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast prior i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1))
          _ ≤ _ := by
            rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact_mod_cast (Finset.card_filter_le _ _).trans ((Finset.card_range d).le.trans hd)
      have lim : 10 / (m:ℝ) ≤ 10 / 8192 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hl)
      by_cases hdu : u ≤ d
      · linarith only [cap,lim,a,Growth.H_mono m hdu]
      obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hdu)
      have tail : Above (T^[d] m) t := by
        intro i hi
        rw [← Function.iterate_add_apply]
        exact ha _ (by omega)
      have es : H m u = H m d + H (T^[d] m) t := by
        unfold H mass odds
        simp only [Finset.sum_filter]
        rw [ht, Finset.sum_range_add]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [add_comm d, Function.iterate_add_apply]
      have pos := iter_pos hm d
      rcases lt_or_ge (T^[d] m) 8192 with b|b
      · linarith only [cap,lim,a,es,tiny _ _ pos b tail]
      have v := ih (T^[d] m) drop t b (drop.le.trans hu) tail
      have pay : (10:ℝ)/m + 200/m ≤ 200/T^[d] m := by
        rw [←add_div,show (10:ℝ)+200=210 by norm_num]
        exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by exact_mod_cast save)
      linarith only [a,pay,es,v]
    · have arr : T^[288] m < 8192 := (arrives m hu b hb).trans (by decide)
      linarith only [short m u 288 hm arr ha,cap]

end PassLow

open PassLow in
theorem small (m u : ℕ) (hm : 0 < m) (hu : m ≤ 1990656) (ha : Above m u) :
    H m u ≤ (78 : ℝ) / 100 := by
  by_cases h : m < 8192
  · linarith only [tiny m u hm h ha]
  exact (le_add_of_nonneg_right (by positivity)).trans (reserve m u (by omega) hu ha)

end Collatz.P.S0249Aux

namespace Collatz.P.S0249Aux
open Real Loop S0224Aux Finset

private lemma middle_add (n d u : ℕ) : H n (d + u) = H n d + H (T^[d] n) u := by
  unfold H mass odds
  simp only [sum_filter]
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [add_comm d, Function.iterate_add_apply]

/-- Split at the first small input. The estimate for the suffix does
not require the remaining inputs to stay small. -/
theorem path {n k : ℕ} (hn : 0 < n) (s : Simple n k) (h : Above n k) :
    H n k ≤ 2078/1000 := by
  by_cases ex : ∃ i, i < k ∧ T^[i] n ≤ 1990656
  · let j := Nat.find ex
    have a : j < k ∧ T^[j] n ≤ 1990656 := Nat.find_spec ex
    have g : ∀ i < j, 1990656 < T^[i] n := by
      intro i hi
      exact lt_of_not_ge (fun e => Nat.find_min ex hi ⟨hi.trans a.1,e⟩)
    have p := Heavy.harmonic (n:=n) (fun i l il lj => s i l il (lj.trans a.1)) g
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le a.1.le
    have b : Above (T^[j] n) u := by
      intro i hi
      rw [←Function.iterate_add_apply]
      exact h _ (by omega)
    have q := small _ _ (iter_pos hn j) a.2 b
    rw [hu,middle_add]
    linarith only [p,q]
  · have g : ∀ i < k, 1990656 < T^[i] n := by
      intro i hi
      exact lt_of_not_ge (fun e => ex ⟨i,hi,e⟩)
    linarith only [Heavy.harmonic s g]

/-- On every simple segment stopping before the first 1, the product
of the affine corrections is strictly less than two. -/
theorem sharp {n k : ℕ} (hn : 0<n) (s : Simple n k) (h : Above n k) :
    2^k * T^[k] n < 2 * n * 3^oddCount T n k := by
  have b : 0 < (T^[k] n:ℝ) := by exact_mod_cast iter_pos hn _
  suffices (2:ℝ)^k*T^[k] n < 2*n*3^oddCount T n k by exact_mod_cast this
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) b.ne',log_mul (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity),log_pow,log_pow]
  linarith only [log_residue hn k,path hn s h,log_two_gt_d9]

end Collatz.P.S0249Aux

namespace Collatz.P.S0249Aux
open Collatz Collatz.Loop S0224Aux

/-- Either of the two integer exponents can be recovered from the other
and the two endpoints. Here the last point is allowed to repeat an earlier
one, but no input may equal 1. -/
theorem pin {n k : ℕ} (hn : 0 < n) (s : Simple n k) (h : Above n k) (a j : ℕ) :
    (n * 3^a ≤ 2^k * T^[k] n ↔ a ≤ oddCount T n k) ∧
    (n * 3^oddCount T n k ≤ 2^j * T^[k] n ↔ k ≤ j) := by
  have bound := sharp hn s h
  have under : n * 3^oddCount T n k ≤ 2^k * T^[k] n := by
    rw [T003_affine,mul_comm n]
    exact Nat.le_add_right _ _
  constructor
  · constructor
    · intro e
      by_contra! u
      have v := Nat.mul_le_mul_left n
        (Nat.pow_le_pow_right (by decide : 0<3) (show oddCount T n k + 1 ≤ a from u))
      rw [pow_succ] at v
      linarith only [e,bound,v,Nat.zero_le (n*3^oddCount T n k)]
    · intro e
      exact (Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by decide) e)).trans under
  · constructor
    · intro e
      by_contra! u
      have v := Nat.mul_le_mul_right (T^[k] n)
        (Nat.pow_le_pow_right (by decide : 0<2) (show j+1 ≤ k from u))
      rw [pow_succ] at v
      linarith only [e,bound,v]
    · intro e
      exact under.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) e))

/-- The integer logarithm recovers the odd count even when dividing
by the starting value is inexact. -/
theorem pin_odd {n k : ℕ} (hn : 0 < n) (s : Simple n k) (h : Above n k) :
    Nat.log 3 (2^k*T^[k] n/n) = oddCount T n k := by
  let t := 2^k*T^[k] n/n
  have q (a : ℕ) : 3^a ≤ t ↔ a ≤ oddCount T n k := by
    rw [←(pin hn s h a 0).1, Nat.le_div_iff_mul_le hn, mul_comm]
  have p : 0 < t := (q 0).mpr (Nat.zero_le _)
  exact Nat.le_antisymm ((q _).mp (Nat.pow_log_le_self _ p.ne'))
    (Nat.le_log_of_pow_le (by decide) ((q _).mpr le_rfl))

/-- Take the ceiling of the ratio, then its base-two ceiling logarithm.
Both operations recover the exact number of steps, including zero. -/
theorem pin_time {n k : ℕ} (hn : 0 < n) (s : Simple n k) (h : Above n k) :
    Nat.clog 2 ((n*3^oddCount T n k + (T^[k] n - 1))/T^[k] n) = k := by
  let y := T^[k] n
  have yp : 0 < y := iter_pos hn k
  have q (j : ℕ) : (n*3^oddCount T n k + (y-1))/y ≤ 2^j ↔ k ≤ j := by
    rw [←(pin hn s h 0 j).2, Nat.div_le_iff_le_mul_add_pred yp]
    rw [mul_comm y, Nat.add_le_add_iff_right]
  apply Nat.le_antisymm
  · exact (Nat.clog_le_iff_le_pow (by decide)).mpr ((q _).mpr le_rfl)
  · exact (q _).mp (Nat.le_pow_clog (by decide) _)

private theorem initial {n k : ℕ} (hn : 0 < n) (hit : T^[k] n = 1)
    (first : ∀ i, i < k → T^[i] n ≠ 1) : Simple n k ∧ Above n k := by
  have s : Simple n k := by
    intro i j ij jk e
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le jk.le
    apply first (d+i) (by omega)
    rw [Function.iterate_add_apply,e,←Function.iterate_add_apply,show d+j=k by omega,hit]
  have h : Above n k := by
    intro i hi
    have := first i hi
    have := iter_pos hn i
    omega
  exact ⟨s,h⟩

/-- At a first hit of 1 each count determines the other given the start. -/
theorem pin_first {n k : ℕ} (hn : 0 < n) (hit : T^[k] n = 1)
    (first : ∀ i, i < k → T^[i] n ≠ 1) :
    Nat.log 3 (2^k/n) = oddCount T n k ∧ Nat.clog 2 (n*3^oddCount T n k) = k := by
  obtain ⟨s,h⟩ := initial hn hit first
  simpa only [hit,mul_one,Nat.sub_self,add_zero,Nat.div_one] using
    And.intro (pin_odd hn s h) (pin_time hn s h)

end Collatz.P.S0249Aux

open Collatz in
theorem Collatz.P.S0249 : Collatz.S.S0249 := by
  intro n k hn hit first
  obtain ⟨s,h⟩ := S0249Aux.initial hn hit first
  simpa only [hit,mul_one] using S0249Aux.sharp hn s h

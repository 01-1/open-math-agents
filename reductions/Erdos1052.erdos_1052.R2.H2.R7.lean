import OMAReductions.R_Erdos1052_erdos_1052_R2

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem chunk_local_three_nodes :
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let buckets : Array ℕ := #[
    491363, 37261057798822863275694019, 1363265304310482825456210144265991, 62930973971, 20621265648227, 224928265821771583, 28926832215763, 16657602944537892293054412841,
    9635935302027976004461, 12615534671928861381833599, 125785846364016312113, 36726526382879941813, 46697412258487897, 70717034942662206847259533409, 2314562150594069, 172961575311379291193,
    131213437927414100171, 1595054599072508771, 1712050664174016541249659401, 117638682820516427, 1215699069012717539493432002238449, 136439129281183672892477, 1440113831164199773, 15094948554162608847304164217070969,
    518210882724948265111219, 6453797729543641181, 63351411159597587149644919326842869, 177975991553251482551, 331046122511413, 1663749706984431525882373, 9770366022251, 449826465501924566937941,
    2581246162049, 2826465623296721392201, 2415867418880135852772263, 5553467872286511365692151, 21237042575294773860251106662663, 2172284284324635521, 23817962188633812542076203399, 53647348764073,
    1545380138393045179493189321155956829, 14217342613349, 981454135867808917427, 512992641279570859983553768711, 4975177438499, 17559187496052103335419023959171338699, 112189391792216103082557369239, 19447807088164283776499,
    2173308089764169741, 261519063118712976731837793687312585503, 15299171216185184976551205928455017, 7679527647721911167, 250239238694629838748751497171090208319669633, 250380302274122823136729, 247126861193906383903364376594709, 493666360752450549724453,
    5613661899545998693, 378969765264347, 1031022430786653160355099202321715922579, 6994854831967010320361081, 59688211919251562850186777775195289, 348197589837285041406788099601863564022386111099, 34147541157351551071314082692329, 799583220722519,
    12869820444571594554316554460436347, 111557118733, 1592424922495664470077712494607, 6003897083461, 20166858589, 25582665376631628352386059, 5219014069449542671073, 17587685103977293807,
    17969106098545843, 2866549723, 17416303088118309960831341, 32221163415911, 690709694239770142397, 49621570524201369085147783211, 456921139698232383977729639, 436565462937211,
    222700672185451255680907866447161, 29569022670877339968344005452577289, 14887442587619567894244313, 240253534583960281, 9030999478860880892263577830388179691, 72278607210615202236214339493293, 29319193055033908781356813025178229, 199883,
    392500625729556397, 101170362870629787409, 1184138634185129865413529320320333, 69476774456900811474950133677923, 9099461711856997625894011848737, 153091449569197, 82775816179530986639524646269810644723248723507607342116202001283590181, 326900174205855388830487,
    95021316149, 60179708779, 1227182691493841, 25685594217361291, 51891231470535282082484470540885702654038721, 2486384990945813, 5183414060378311496481481, 980813481367367707,
    75107440841596864821431, 16963064848334897508151686229, 15103688151956969113437628391, 59102305179494168725909265407033, 80798724734385424151392209884923, 133031557860050676388043171290949, 119414700771089, 125849880278918910019255793,
    142236744255832712882434747, 4964443740016981400632497165540061661, 6954260662694677425406554471709, 17987608496098667749249, 5695157932094809001, 4615658131290867991153, 17585144338327347092889811056496470855125993, 141926084333506901,
    9846290313026711408824405937244553197116765793843542333577401, 432047848432229420830761204159046774526839, 8725121213337351813587674988334161635461583, 25863543954004870200706857955303012151441, 19590446912215723698658149801383958239579183619723414594113, 35066923747641305011382975011, 7577710380271477893564095464635318661563410686816771974135562675209115855907091489482857028595316262483913989384685507955506439855905111032029060746398517104895350965931208328667681533348025441318974360471334602960754934727848237424523628159937461357505753678924924821021548851577606684826950022122748559388091195573060917980511655134279174601413946040010949766177887722762737672560752300572246716022579633
  ]
  let hint (q : ℕ) : ℕ :=
    if q = 9271 then 73 else
    if q = 13207 then 47 else
    if q = 13393 then 59 else
    if q = 495553 then 277 else
    if q = 2885960191 then 89 else
    q.gcd (buckets[q % 127]?.getD 1)
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool :=
    decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ :=
    L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lower (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) : ℕ :=
    v.foldl (fun a h => if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a) (64*N+1)
  let firstHit (v : List Hit) : Option Hit :=
    v.foldl (fun (x : Option Hit) h => match x with
      | none => some h
      | some prev => if h.1 < prev.1 then some h else x) none
  let debit (L : List ℕ) : ℕ → List ℕ :=
    L.foldr (fun p (f : ℕ → List ℕ) t => if t%p=0 then f (t/p) else p::f t) (fun _ => [])
  let den (s : St) : ℕ := 5*s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((2^s.2.2)/(2*den s-2^s.2.2)+1)
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  let tailPower (N : ℕ) : ℕ := 2^((64*N+1).log2+1)
  let mersenneCost (N : ℕ) : ℕ :=
    ((row N 1).map (fun h => rounded 2 (h.1-1))).sum + rounded 4 (tailPower N-2)
  let totalCost (N : ℕ) (L : List ℕ) (hs : List Hit) : ℕ :=
    mersenneCost N + (L.map (fun p => rounded 2 (lower N L hs p-1))).sum
  let below (s : St) (m : ℕ) : Bool :=
    decide (2^s.2.2*(2^64+1)*scale < 2^65*den s*(scale-m))
  let skip (s : St) (q : ℕ) : St := (q+1,s.2.1,s.2.2)
  let take (s : St) (r : Hit) : St := (r.1+1,debit s.2.1 r.2.1 ++ [r.1],s.2.2+r.2.2)
  let step (s : St) : Step :=
    if 2*den s ≤ 2^s.2.2 then .inl true else
      let N := cutoff s
      let v := hits N s.2.1
      if below s (totalCost N s.2.1 v) then .inl false else
        match firstHit v with
        | none => .inr (.inl (skip s (64*N)))
        | some h => .inr (.inr (h,skip s h.1,take s h))
  let accepted (k : ℕ) : St → Bool :=
    Nat.rec (motive := fun _ => St → Bool) (fun _ => false) (fun _ recurse s =>
      match step s with
      | .inl _ => true
      | .inr (.inl v) => recurse v
      | .inr (.inr (_,v,w)) => recurse v && recurse w) k
  accepted 40 (8,[19,19,181],19) = true := by
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let buckets : Array ℕ := #[
    491363, 37261057798822863275694019, 1363265304310482825456210144265991, 62930973971, 20621265648227, 224928265821771583, 28926832215763, 16657602944537892293054412841,
    9635935302027976004461, 12615534671928861381833599, 125785846364016312113, 36726526382879941813, 46697412258487897, 70717034942662206847259533409, 2314562150594069, 172961575311379291193,
    131213437927414100171, 1595054599072508771, 1712050664174016541249659401, 117638682820516427, 1215699069012717539493432002238449, 136439129281183672892477, 1440113831164199773, 15094948554162608847304164217070969,
    518210882724948265111219, 6453797729543641181, 63351411159597587149644919326842869, 177975991553251482551, 331046122511413, 1663749706984431525882373, 9770366022251, 449826465501924566937941,
    2581246162049, 2826465623296721392201, 2415867418880135852772263, 5553467872286511365692151, 21237042575294773860251106662663, 2172284284324635521, 23817962188633812542076203399, 53647348764073,
    1545380138393045179493189321155956829, 14217342613349, 981454135867808917427, 512992641279570859983553768711, 4975177438499, 17559187496052103335419023959171338699, 112189391792216103082557369239, 19447807088164283776499,
    2173308089764169741, 261519063118712976731837793687312585503, 15299171216185184976551205928455017, 7679527647721911167, 250239238694629838748751497171090208319669633, 250380302274122823136729, 247126861193906383903364376594709, 493666360752450549724453,
    5613661899545998693, 378969765264347, 1031022430786653160355099202321715922579, 6994854831967010320361081, 59688211919251562850186777775195289, 348197589837285041406788099601863564022386111099, 34147541157351551071314082692329, 799583220722519,
    12869820444571594554316554460436347, 111557118733, 1592424922495664470077712494607, 6003897083461, 20166858589, 25582665376631628352386059, 5219014069449542671073, 17587685103977293807,
    17969106098545843, 2866549723, 17416303088118309960831341, 32221163415911, 690709694239770142397, 49621570524201369085147783211, 456921139698232383977729639, 436565462937211,
    222700672185451255680907866447161, 29569022670877339968344005452577289, 14887442587619567894244313, 240253534583960281, 9030999478860880892263577830388179691, 72278607210615202236214339493293, 29319193055033908781356813025178229, 199883,
    392500625729556397, 101170362870629787409, 1184138634185129865413529320320333, 69476774456900811474950133677923, 9099461711856997625894011848737, 153091449569197, 82775816179530986639524646269810644723248723507607342116202001283590181, 326900174205855388830487,
    95021316149, 60179708779, 1227182691493841, 25685594217361291, 51891231470535282082484470540885702654038721, 2486384990945813, 5183414060378311496481481, 980813481367367707,
    75107440841596864821431, 16963064848334897508151686229, 15103688151956969113437628391, 59102305179494168725909265407033, 80798724734385424151392209884923, 133031557860050676388043171290949, 119414700771089, 125849880278918910019255793,
    142236744255832712882434747, 4964443740016981400632497165540061661, 6954260662694677425406554471709, 17987608496098667749249, 5695157932094809001, 4615658131290867991153, 17585144338327347092889811056496470855125993, 141926084333506901,
    9846290313026711408824405937244553197116765793843542333577401, 432047848432229420830761204159046774526839, 8725121213337351813587674988334161635461583, 25863543954004870200706857955303012151441, 19590446912215723698658149801383958239579183619723414594113, 35066923747641305011382975011, 7577710380271477893564095464635318661563410686816771974135562675209115855907091489482857028595316262483913989384685507955506439855905111032029060746398517104895350965931208328667681533348025441318974360471334602960754934727848237424523628159937461357505753678924924821021548851577606684826950022122748559388091195573060917980511655134279174601413946040010949766177887722762737672560752300572246716022579633
  ]
  let hint (q : ℕ) : ℕ :=
    if q = 9271 then 73 else
    if q = 13207 then 47 else
    if q = 13393 then 59 else
    if q = 495553 then 277 else
    if q = 2885960191 then 89 else
    q.gcd (buckets[q % 127]?.getD 1)
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool :=
    decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ :=
    L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lower (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) : ℕ :=
    v.foldl (fun a h => if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a) (64*N+1)
  let firstHit (v : List Hit) : Option Hit :=
    v.foldl (fun (x : Option Hit) h => match x with
      | none => some h
      | some prev => if h.1 < prev.1 then some h else x) none
  let debit (L : List ℕ) : ℕ → List ℕ :=
    L.foldr (fun p (f : ℕ → List ℕ) t => if t%p=0 then f (t/p) else p::f t) (fun _ => [])
  let den (s : St) : ℕ := 5*s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((2^s.2.2)/(2*den s-2^s.2.2)+1)
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  let tailPower (N : ℕ) : ℕ := 2^((64*N+1).log2+1)
  let mersenneCost (N : ℕ) : ℕ :=
    ((row N 1).map (fun h => rounded 2 (h.1-1))).sum + rounded 4 (tailPower N-2)
  let totalCost (N : ℕ) (L : List ℕ) (hs : List Hit) : ℕ :=
    mersenneCost N + (L.map (fun p => rounded 2 (lower N L hs p-1))).sum
  let below (s : St) (m : ℕ) : Bool :=
    decide (2^s.2.2*(2^64+1)*scale < 2^65*den s*(scale-m))
  let skip (s : St) (q : ℕ) : St := (q+1,s.2.1,s.2.2)
  let take (s : St) (r : Hit) : St := (r.1+1,debit s.2.1 r.2.1 ++ [r.1],s.2.2+r.2.2)
  let step (s : St) : Step :=
    if 2*den s ≤ 2^s.2.2 then .inl true else
      let N := cutoff s
      let v := hits N s.2.1
      if below s (totalCost N s.2.1 v) then .inl false else
        match firstHit v with
        | none => .inr (.inl (skip s (64*N)))
        | some h => .inr (.inr (h,skip s h.1,take s h))
  let accepted (k : ℕ) : St → Bool :=
    Nat.rec (motive := fun _ => St → Bool) (fun _ => false) (fun _ recurse s =>
      match step s with
      | .inl _ => true
      | .inr (.inl v) => recurse v
      | .inr (.inr (_,v,w)) => recurse v && recurse w) k
  change accepted 40 (8,[19,19,181],19) = true
  have c0 : accepted 40 (8,[19,19,181],19) = true := by decide +kernel
  exact c0



set_option maxRecDepth 40000 in
set_option maxHeartbeats 2000000 in
theorem cached_row_rules
    (screen : ℕ → Bool)
    (rowsAt : ℕ → List (ℕ × ℕ × List ℕ))
    (rawRow : ℕ → ℕ → List (ℕ × ℕ × ℕ))
    (checkedRowCatalog : ∀ i : Fin 251, (rowsAt i.val).all (fun v =>
      v.2.2 == ((List.range v.2.1).map (·+1)).filter (fun b => screen (2^b*v.1-1))) = true)
    (raw_mem_row_of_form : ∀ {N q b t : ℕ}, 0 < t → 1 ≤ b → q+1=2^b*t →
      N ≤ q → q ≤ 64*N → screen q = true → (q,t,b) ∈ rawRow N t)
    (raw_row_spec : ∀ {N t : ℕ} {h : ℕ × ℕ × ℕ}, 0 < t → h ∈ rawRow N t →
      N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1=t ∧ 1 ≤ h.2.2 ∧ h.1+1=2^h.2.2*t) :
  let Hit := ℕ × ℕ × ℕ
  let row (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      match (rowsAt (t%251)).find? (fun v => v.1 == t) with
      | none => rawRow N t
      | some v =>
        if v.1 = t ∧ 64*N+1 < 2^(v.2.1+1)*t then
          v.2.2.filterMap (fun b =>
            let q := 2^b*t-1
            if 1 ≤ b ∧ N ≤ q ∧ q ≤ 64*N then some (q,t,b) else none)
        else rawRow N t
  (∀ {N q b t : ℕ}, 0 < t → 1 ≤ b → q+1=2^b*t → N≤q → q≤64*N →
      screen q=true → (q,t,b) ∈ row N t) ∧
    (∀ {N t : ℕ} {h : Hit}, 0<t → h∈row N t →
      N≤h.1 ∧ h.1≤64*N ∧ h.2.1=t ∧ 1≤h.2.2 ∧ h.1+1=2^h.2.2*t) := by
  let Hit := ℕ × ℕ × ℕ
  let row (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      match (rowsAt (t%251)).find? (fun v => v.1 == t) with
      | none => rawRow N t
      | some v =>
        if v.1 = t ∧ 64*N+1 < 2^(v.2.1+1)*t then
          v.2.2.filterMap (fun b =>
            let q := 2^b*t-1
            if 1 ≤ b ∧ N ≤ q ∧ q ≤ 64*N then some (q,t,b) else none)
        else rawRow N t
  have catalogueChecked : ∀ i : Fin 251, (rowsAt i.val).all (fun v =>
      v.2.2 == ((List.range v.2.1).map (·+1)).filter (fun b => screen (2^b*v.1-1))) = true :=
    checkedRowCatalog
  have foundIn {T : Type} (f : T → Bool) (xs : List T) {v : T}
      (hf : xs.find? f = some v) : v ∈ xs := by
    induction xs with
    | nil => simp [List.find?] at hf
    | cons a xs ih =>
      by_cases ha : f a = true
      · have he : a = v := Option.some.inj (by simpa [List.find?,ha] using hf)
        exact List.mem_cons.mpr (Or.inl he.symm)
      · have hfalse : f a = false := by cases hv : f a <;> simp_all
        apply List.mem_cons_of_mem
        exact ih (by simpa [List.find?,hfalse] using hf)
  have mem_row_of_form {N q b t : ℕ} (ht : 0 < t) (hb : 1 ≤ b)
      (heq : q+1 = 2^b*t) (hlo : N ≤ q) (hhi : q ≤ 64*N)
      (hs : screen q = true) : ((q,t,b) : Hit) ∈ row N t := by
    have hraw := raw_mem_row_of_form ht hb heq hlo hhi hs
    have hpow : 2 ≤ 2^b := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
    have hmul := Nat.mul_le_mul_right t hpow
    have hguard : ¬64*N+1 < 2*t := by omega
    have hq : 2^b*t-1 = q := by omega
    cases hf : (rowsAt (t%251)).find? (fun v => v.1 == t) with
    | none => simpa only [row,if_neg hguard,hf] using hraw
    | some v =>
      by_cases ok : v.1 = t ∧ 64*N+1 < 2^(v.2.1+1)*t
      · have emax : b ≤ v.2.1 := by
          by_contra! he
          have pp : 2^(v.2.1+1) ≤ 2^b :=
            Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          have pm := Nat.mul_le_mul_right t pp
          have htmax := ok.2
          omega
        have hrow := foundIn _ _ hf
        have hall := List.all_eq_true.mp (catalogueChecked ⟨t%251,Nat.mod_lt _ (by decide)⟩) v hrow
        have heqs : v.2.2 = ((List.range v.2.1).map (·+1)).filter
            (fun j => screen (2^j*v.1-1)) := by simpa using hall
        have hbin : b ∈ v.2.2 := by
          rw [heqs]
          apply List.mem_filter.mpr
          refine ⟨List.mem_map.mpr ⟨b-1,List.mem_range.mpr (by omega),by omega⟩,?_⟩
          simpa only [ok.1,hq] using hs
        simp only [row,if_neg hguard,hf,if_pos ok]
        apply List.mem_filterMap.mpr
        exact ⟨b,hbin,by simp [hq,hb,hlo,hhi]⟩
      · simpa only [row,if_neg hguard,hf,if_neg ok] using hraw
  have row_spec {N t : ℕ} {h : Hit} (ht : 0 < t) (hr : h ∈ row N t) :
      N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1=t ∧ 1 ≤ h.2.2 ∧ h.1+1=2^h.2.2*t := by
    by_cases hg : 64*N+1 < 2*t
    · simp [row,hg] at hr
    · cases hf : (rowsAt (t%251)).find? (fun v => v.1 == t) with
      | none => exact raw_row_spec ht (by simpa only [row,if_neg hg,hf] using hr)
      | some v =>
        by_cases ok : v.1=t ∧ 64*N+1 < 2^(v.2.1+1)*t
        · simp only [row,if_neg hg,hf,if_pos ok] at hr
          obtain ⟨b,_,he⟩ := List.mem_filterMap.mp hr
          dsimp only at he
          split at he
          next win =>
            have eqh := Option.some.inj he
            subst h
            have pos := Nat.mul_pos (Nat.two_pow_pos b) ht
            exact ⟨win.2.1,win.2.2,rfl,win.1,by dsimp only; omega⟩
          next _ => simp at he
        · exact raw_row_spec ht (by simpa only [row,if_neg hg,hf,if_neg ok] using hr)

  exact ⟨@mem_row_of_form,@row_spec⟩


namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R7

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ (19^2*181^2 : ℕ) →
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
               (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
               u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

def H2 : Prop :=
  let c := (19^2*181^2 : ℕ)
  {a : ℕ | (let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
               (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
               u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2.H2 := by
  intro general square c hc hpow
  by_cases eq : c = (19^2*181^2 : ℕ)
  · subst c
    exact square
  · exact general c hc hpow eq

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7


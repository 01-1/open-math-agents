import OMAStatements.S_oeis_a131357
import Mathlib.Tactic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Order.MonotoneConvergence

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA_oeis_a131357_proof

open OMA.S_oeis_a131357 Filter
open scoped Topology BigOperators

/-! ### Part 1: Basic properties of `next`, `step`, `state` -/

private noncomputable def next (p s : ℕ) : ℕ :=
  sInf {m : ℕ | p < m ∧ Nat.Coprime m s}

private lemma step_eq (st : ℕ × ℕ) :
    step st = (next st.1 st.2 + next (next st.1 st.2) st.2,
      st.2 + (next st.1 st.2 + next (next st.1 st.2) st.2)) := rfl

private lemma coprime_of_bezout {x s u v : ℕ} (h : u * x = v * s + 1) : x.Coprime s := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have h1 : x.gcd s ∣ u * x := dvd_mul_of_dvd_right (Nat.gcd_dvd_left x s) u
  have h2 : x.gcd s ∣ v * s := dvd_mul_of_dvd_right (Nat.gcd_dvd_right x s) v
  rw [h] at h1
  exact Nat.dvd_one.mp ((Nat.dvd_add_right h2).mp h1)

private lemma not_coprime_of_dvd {z s d : ℕ} (hd : 1 < d) (hz : z % d = 0) (hs : s % d = 0) :
    ¬ z.Coprime s := by
  intro h
  have h1 : d ∣ z := Nat.dvd_of_mod_eq_zero hz
  have h2 : d ∣ s := Nat.dvd_of_mod_eq_zero hs
  have h3 : d ∣ 1 := by
    have := Nat.dvd_gcd h1 h2
    rwa [h.gcd_eq_one] at this
  have := Nat.le_of_dvd one_pos h3
  omega

private lemma next_set_nonempty (p s : ℕ) (hs : 0 < s) :
    {x : ℕ | p < x ∧ x.Coprime s}.Nonempty := by
  refine ⟨(p + 1) * s + 1, ?_, ?_⟩
  · nlinarith
  · exact coprime_of_bezout (u := 1) (v := p + 1) (by ring)

private lemma lt_next (p s : ℕ) (hs : 0 < s) : p < next p s :=
  (Nat.sInf_mem (next_set_nonempty p s hs)).1

private lemma next_coprime (p s : ℕ) (hs : 0 < s) : (next p s).Coprime s :=
  (Nat.sInf_mem (next_set_nonempty p s hs)).2

private lemma state_invariants (k : ℕ) :
    0 < (state k).1 ∧ 0 < (state k).2 ∧ (state k).2 ≤ 2 * (state k).1 := by
  induction k with
  | zero =>
    simp [state]
  | succ k ih =>
    rcases ih with ⟨ha, hs, hle⟩
    simp only [state, step_eq]
    set a0 := (state k).1
    set s0 := (state k).2
    have hx : a0 < next a0 s0 := lt_next a0 s0 hs
    have hy : next a0 s0 < next (next a0 s0) s0 := lt_next (next a0 s0) s0 hs
    refine ⟨by omega, by omega, by omega⟩

private lemma state_fst_step_gt (k : ℕ) :
    2 * (state k).1 < (state (k + 1)).1 := by
  have hs : 0 < (state k).2 := (state_invariants k).2.1
  simp only [state, step_eq]
  have hx : (state k).1 < next (state k).1 (state k).2 := lt_next _ _ hs
  have hy : next (state k).1 (state k).2 < next (next (state k).1 (state k).2) (state k).2 :=
    lt_next _ _ hs
  omega

/-! ### Part 2: Verified exact computation of `state 123` -/

private def checkDivs (z s : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => (1 < d) && (z % d == 0) && (s % d == 0) && checkDivs (z + 1) s ds

private lemma checkDivs_sound (z s : ℕ) (ds : List ℕ) (h : checkDivs z s ds = true) :
    ∀ m, z ≤ m → m < z + ds.length → ¬ m.Coprime s := by
  induction ds generalizing z with
  | nil =>
    intro m h1 h2
    simp at h2
    omega
  | cons d ds ih =>
    simp only [checkDivs, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨hd, hzd⟩, hsd⟩, hrest⟩ := h
    intro m hm1 hm2
    simp only [List.length_cons] at hm2
    rcases eq_or_lt_of_le hm1 with rfl | hlt
    · exact not_coprime_of_dvd hd hzd hsd
    · exact ih (z + 1) hrest m (by omega) (by omega)

private def checkNext (p s u : ℕ) (ds : List ℕ) : Bool :=
  let x := p + 1 + ds.length
  (1 < s) && ((u * x) % s == 1) && checkDivs (p + 1) s ds

private lemma checkNext_sound (p s u : ℕ) (ds : List ℕ) (h : checkNext p s u ds = true) :
    next p s = p + 1 + ds.length := by
  simp only [checkNext, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hs, hmod⟩, hdivs⟩ := h
  set x := p + 1 + ds.length
  have hpx : p < x := by omega
  have hcop : x.Coprime s := by
    have hdiv := Nat.div_add_mod (u * x) s
    have hbez : u * x = (u * x / s) * s + 1 := by
      rw [hmod] at hdiv
      linarith
    exact coprime_of_bezout hbez
  apply le_antisymm
  · exact Nat.sInf_le ⟨hpx, hcop⟩
  · apply le_csInf (⟨x, hpx, hcop⟩ : {m : ℕ | p < m ∧ m.Coprime s}.Nonempty)
    intro m ⟨hm1, hm2⟩
    by_contra hlt
    push Not at hlt
    exact checkDivs_sound (p + 1) s ds hdivs m (by omega) (by omega) hm2

private noncomputable def iterStep : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, st => st
  | n + 1, st => iterStep n (step st)

private lemma iterStep_step (n : ℕ) (st : ℕ × ℕ) :
    iterStep n (step st) = step (iterStep n st) := by
  induction n generalizing st with
  | zero => rfl
  | succ n ih => exact ih (step st)

private lemma state_eq_iterStep (n : ℕ) : state n = iterStep n (2, 3) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [state, ih, iterStep, iterStep_step]

private def checkChain (a0 s0 : ℕ) : List (ℕ × List ℕ × ℕ × List ℕ) → ℕ → ℕ → Bool
  | [], a', s' => (a0 == a') && (s0 == s')
  | (ux, dx, uy, dy) :: rest, a', s' =>
    let x := a0 + 1 + dx.length
    let y := x + 1 + dy.length
    checkNext a0 s0 ux dx && checkNext x s0 uy dy && checkChain (x + y) (s0 + (x + y)) rest a' s'

private lemma checkChain_sound (certs : List (ℕ × List ℕ × ℕ × List ℕ)) (a0 s0 a' s' : ℕ)
    (h : checkChain a0 s0 certs a' s' = true) :
    iterStep certs.length (a0, s0) = (a', s') := by
  induction certs generalizing a0 s0 with
  | nil =>
    simp only [checkChain, Bool.and_eq_true, beq_iff_eq] at h
    simp [iterStep, h.1, h.2]
  | cons c rest ih =>
    rcases c with ⟨ux, dx, uy, dy⟩
    simp only [checkChain, Bool.and_eq_true] at h
    obtain ⟨⟨hx, hy⟩, hrest⟩ := h
    have hnx : next a0 s0 = a0 + 1 + dx.length := checkNext_sound a0 s0 ux dx hx
    have hny : next (a0 + 1 + dx.length) s0 = (a0 + 1 + dx.length) + 1 + dy.length :=
      checkNext_sound (a0 + 1 + dx.length) s0 uy dy hy
    simp only [List.length_cons, iterStep, step_eq, hnx, hny]
    exact ih _ _ hrest

private lemma iterStep_add (m n : ℕ) (st : ℕ × ℕ) :
    iterStep (m + n) st = iterStep n (iterStep m st) := by
  induction m generalizing st with
  | zero => simp [iterStep]
  | succ m ih =>
    rw [Nat.succ_add]
    exact ih (step st)

private def certsA : List (ℕ × List ℕ × ℕ × List ℕ) :=
[
  (1, [3], 2, []),
  (11, [2], 1, [2]),
  (13, [], 5, [2, 3, 2]),
  (29, [5, 2, 3, 2], 31, [2]),
  (151, [], 43, [2, 3, 2, 5, 2]),
  (355, [], 177, [2]),
  (675, [], 499, [2]),
  (1547, [3, 2], 1927, [2]),
  (3907, [], 1181, [2, 3, 2]),
  (7111, [], 3779, [2, 3, 2]),
  (12547, [], 10379, [2, 3, 2]),
  (23983, [], 15347, [2, 3, 2]),
  (62191, [], 2107, [2, 3, 2, 11, 2]),
  (98455, [], 23895, [2]),
  (165917, [], 2695, [2]),
  (235661, [3, 2, 5, 2, 13, 2, 3, 2], 325687, [2]),
  (312337, [], 893255, [2, 3, 2]),
  (1374655, [], 493727, [2, 3, 2]),
  (679393, [], 30449, [2, 3, 2]),
  (6737059, [], 4374431, [2, 3, 2]),
  (5036549, [5, 2, 3, 2], 13840201, [2]),
  (18962251, [], 20402893, [2, 3, 2, 5, 2]),
  (29402457, [], 6868317, [2]),
  (112317321, [], 57582347, [2]),
  (229595765, [3, 2], 22588357, [2]),
  (189742261, [], 193015937, [2, 3, 2]),
  (1031022487, [], 184130867, [2, 3, 2]),
  (11278165, [], 746430389, [2, 3, 2]),
  (3519252715, [], 608797607, [2, 3, 2]),
  (1569018421, [], 40774907, [2, 3, 2]),
  (11939526307, [], 2298637775, [2, 3, 2]),
  (11041537279, [], 18041784629, [2, 3, 2]),
  (59446074847, [], 64547039987, [2, 3, 2]),
  (104803163353, [], 80132536301, [2, 3, 2]),
  (237178066387, [], 233767001759, [2, 3, 2]),
  (75899381257, [], 375952672883, [2, 3, 2]),
  (318499882951, [], 457315957033, [2, 3, 2, 5, 2]),
  (1658783277909, [], 264986816255, [2]),
  (1726688286665, [], 521756987075, [2]),
  (7524555455783, [3, 2], 1665117253489, [2]),
  (718285874065, [], 5388335637893, [2, 3, 2]),
  (29757969186595, [], 6575580683537, [2, 3, 2]),
  (32739554699755, [], 14818698782855, [2, 3, 2]),
  (115959482902507, [], 93747487853729, [2, 3, 2]),
  (16291354094395, [], 208893619017145, [2, 3, 2, 149, 2]),
  (1865176741957, [], 476682355290479, [2]),
  (519013220818345, [], 919105459366951, [2]),
  (1409028167536033, [3, 2, 5, 2], 1387830515401061, [2, 3, 2]),
  (2793008912244835, [], 67783252329689, [2, 3, 2]),
  (4173784950813787, [], 6097407962859623, [2, 3, 2]),
  (12268278672259951, [], 16907350027612843, [2, 3, 2, 5, 2]),
  (24168477470664503, [], 23266995450843583, [2]),
  (10547704604382475, [], 24737303158260995, [2]),
  (116823819178842545, [3, 2], 21983098822969477, [2]),
  (245411321405514103, [], 42999907587786503, [2, 3, 2]),
  (504699266919872359, [], 373801260536107535, [2, 3, 2]),
  (757852126221107509, [], 584299711384367561, [2, 3, 2]),
  (1260070797053783587, [], 1674708252340470095, [2, 3, 2]),
  (2360526218798084791, [], 1466913435984471029, [2, 3, 2]),
  (2901843598711829983, [], 3536318749798259567, [2, 3, 2]),
  (15843623092917012673, [], 15344618658846840485, [2, 3, 2]),
  (26816416009078772563, [], 2063564217178391399, [2, 3, 2])
]

private def certsB : List (ℕ × List ℕ × ℕ × List ℕ) :=
[
  (15327938255451202663, [], 51103048513805271791, [2, 3, 2]),
  (142507162647696794443, [], 31023436415029746383, [2, 3, 2]),
  (210852783214466974717, [], 165637001143590555203, [2, 3, 2]),
  (545532731933070071491, [], 22829445364801054033, [2, 3, 2, 5, 2]),
  (29818815915611554581, [], 1012553047356470279247, [2]),
  (1573888821620402078909, [], 2272740884294494619191, [2]),
  (2352386884531461924779, [3, 2], 4359406344743830292221, [2]),
  (7966109435718941685445, [], 3019379021266810357517, [2, 3, 2]),
  (206308782682429098541, [], 17555621613684475413065, [2, 3, 2]),
  (14741077841759728742395, [], 3601991965459749239807, [2, 3, 2]),
  (45821892043362959438863, [], 44413035772984211295545, [2, 3, 2]),
  (21269294211930835133107, [], 135156250080248681007263, [2, 3, 2]),
  (176159267939903762450389, [], 269427675970671902553089, [2, 3, 2]),
  (191920243183149977017471, [], 515866173834358487264905, [2, 3, 2, 7, 2]),
  (445780565377562261298485, [], 456668416181235382169119, [2]),
  (729702971887476642407949, [], 752603833794102415381735, [2]),
  (2330174683716558877882991, [3, 2], 3915828763883767936027777, [2]),
  (7529714105010233284217665, [], 4254303522444027245035925, [2, 3, 2]),
  (2722945837355772214250857, [], 16049599405514486256726653, [2, 3, 2]),
  (2138377309623869775067291, [], 23600093095265404263313127, [2, 3, 2]),
  (11808638478178247962921033, [], 22889420608618384962985913, [2, 3, 2, 7, 2, 67, 2, 3, 2]),
  (38480886583118171222454247, [], 122170527174834324649066343, [2, 3, 2]),
  (111063927185584636756085719, [], 61668924663951480540098099, [2, 3, 2]),
  (179548342177711041028003273, [], 216534706958945586769059401, [2, 3, 2]),
  (950897231703235988033321887, [], 876465464509944898317640475, [2, 3, 2]),
  (176454035169661957388556569, [5, 2, 3, 2], 2440260289890249160665008311, [2]),
  (4880520579780498321330017191, [], 2352445342913415109828996003, [2, 3, 2, 5, 2]),
  (5243103852758695617960260097, [], 8522382060803760077601131931, [2]),
  (4822549970656498692723252699, [73, 2], 17673319778298245092694324721, [2]),
  (24247134050973667099135765497, [], 30253158422724271873156831343, [2]),
  (31893785235236434122243427645, [], 61667443128223818042067216739, [2]),
  (73821687516110166789364029113, [5, 2], 20328229694821749298945602569, [2]),
  (15953800519986689323223131161, [], 270464514486841601328637050473, [2]),
  (180674715732694211490636817087, [3, 2, 7, 2], 90681310372901535532698726293, [2, 3, 2]),
  (765756117548424285800892758971, [], 1119334359633282045493161565487, [2, 3, 2]),
  (2237831586208994494207272366631, [], 2475823985211353709553607726507, [2, 3, 2]),
  (2032380928695191781661719417403, [], 3061192236396686953252984869047, [2, 3, 2]),
  (264313335483201636297069579637, [], 4008195839169836145376817324405, [2, 3, 2]),
  (10382514854886567370548491716075, [], 13664900202928777462026721146431, [2, 3, 2]),
  (30099486911489474143195557741103, [], 17914487261233526070612297788969, [2, 3, 2]),
  (64251391828809357991605545929363, [], 79983642072574890969303906899041, [2, 3, 2, 67, 2]),
  (96362098099562826439264003015333, [], 237692844197845144039536127487, [2]),
  (106961779889030314817791257369373, [], 71359739012954252771326695690007, [2]),
  (367390885647125643339091576664843, [3, 2], 509106195097343771195584872945037, [2]),
  (573561841816090046814842407318201, [], 356421447365349763999434449981297, [2, 3, 2]),
  (1026052684995359368829903258491165, [], 941089807685996346519779861284697, [2, 3, 2]),
  (1799436990825910309925437282846459, [], 2853736247334328269392879706346439, [2, 3, 2]),
  (2752612786453336501692759012380413, [], 3124897079252893040623323589585421, [2, 3, 2]),
  (6671747548762014982506643440336355, [], 8596625840453461526796987601648895, [2, 3, 2]),
  (33050555252863850127977661106709257, [], 12292412820044529529965781192181963, [2, 3, 2]),
  (40330826340143801521526291305700191, [], 67385618223137914162109280963263113, [2, 3, 2, 5, 2]),
  (54158938412793376441046635074470197, [], 148181309724512229152499015849564319, [2]),
  (223948223746547893832283580514726665, [], 147155869161727485403525266595196875, [2]),
  (405924002504718136338962678292442535, [3, 2], 368562501914968018689395932280116465, [2]),
  (357127388490398605221705843689086801, [], 1234486291922391289757950627438929847, [2, 3, 2, 29, 2]),
  (1618741683676345169478479833234994393, [], 1007673242494855162186714256899659715, [2]),
  (1655215841623851434794671528515592485, [], 1081609815879199551110679229524410543, [2]),
  (3495162284403839363661274236066059567, [3, 2], 10458287423771390428403357075233019857, [2]),
  (81811896404991320170039299154365217, [], 18056453382649176846269213441897238317, [2, 3, 2]),
  (3517770975145889668823425191302387617, [], 7552991150246520094269699582644074637, [2, 3, 2]),
  (39848600930969941062191179180609568947, [], 25410705983815278735683261136502668863, [2, 3, 2])
]

private lemma state_123 :
    state 123 = (83993546975791088707907013798481625898, 167987093951582177415814027596963251010) := by
  have hA : checkChain 2 3 certsA 36426394442366387706 72852788884732775010 = true := by decide
  have hB : checkChain 36426394442366387706 72852788884732775010 certsB 83993546975791088707907013798481625898 167987093951582177415814027596963251010 = true := by decide
  have hlenA : certsA.length = 62 := by decide
  have hlenB : certsB.length = 61 := by decide
  have hsA : iterStep 62 (2, 3) = (36426394442366387706, 72852788884732775010) := by
    rw [← hlenA]
    exact checkChain_sound certsA 2 3 _ _ hA
  have hsB : iterStep 61 (36426394442366387706, 72852788884732775010) = (83993546975791088707907013798481625898, 167987093951582177415814027596963251010) := by
    rw [← hlenB]
    exact checkChain_sound certsB 36426394442366387706 72852788884732775010 _ _ hB
  rw [state_eq_iterStep, show (123 : ℕ) = 62 + 61 by rfl, iterStep_add, hsA, hsB]

/-! ### Part 3: Elementary inclusion-exclusion gap bound -/

private lemma coprime_iff_forall_primeFactors_not_dvd {m s : ℕ} (hs : 0 < s) :
    m.Coprime s ↔ ∀ q ∈ s.primeFactors, ¬ q ∣ m := by
  constructor
  · intro h q hq hqm
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqs : q ∣ s := Nat.dvd_of_mem_primeFactors hq
    have h1 : q ∣ 1 := by
      have := Nat.dvd_gcd hqm hqs
      rwa [h.gcd_eq_one] at this
    exact hqp.not_dvd_one h1
  · intro h
    by_contra hnc
    rw [Nat.coprime_iff_gcd_eq_one] at hnc
    set g := m.gcd s
    have hg0 : g ≠ 0 := by
      intro hg
      have : s = 0 := (Nat.gcd_eq_zero_iff.mp hg).2
      omega
    have hgp : g.minFac.Prime := Nat.minFac_prime hnc
    have hgm : g.minFac ∣ m := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left m s)
    have hgs : g.minFac ∣ s := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right m s)
    have hmem : g.minFac ∈ s.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hgp, hgs, by omega⟩
    exact h g.minFac hmem hgm

private lemma prod_dvd_iff_forall_dvd {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (m : ℕ) :
    (∏ q ∈ S, q) ∣ m ↔ ∀ q ∈ S, q ∣ m := by
  constructor
  · intro h q hq
    exact dvd_trans (Finset.dvd_prod_of_mem id hq) h
  · intro h
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert x s ha ih =>
      rw [Finset.prod_insert ha]
      have hcop : x.Coprime (∏ q ∈ s, q) := by
        apply Nat.Coprime.prod_right
        intro q hq
        exact (Nat.coprime_primes (hS x (Finset.mem_insert_self x s))
          (hS q (Finset.mem_insert_of_mem hq))).mpr (fun hEq => ha (hEq ▸ hq))
      exact hcop.mul_dvd_of_dvd_of_dvd (h x (Finset.mem_insert_self x s))
        (ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))
          (fun q hq => h q (Finset.mem_insert_of_mem hq)))

private lemma card_filter_dvd_Ioc (p L d : ℕ) (hd : 0 < d) :
    ((Finset.Ioc p (p + L)).filter (fun m => d ∣ m)).card = (p + L) / d - p / d := by
  have hbij : ((Finset.Ioc (p / d) ((p + L) / d)).card) =
      ((Finset.Ioc p (p + L)).filter (fun m => d ∣ m)).card := by
    apply Finset.card_nbij' (fun k => d * k) (fun m => m / d)
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_Ioc, Finset.mem_filter] at hk ⊢
      refine ⟨⟨?_, ?_⟩, dvd_mul_right d k⟩
      · have h1 := Nat.div_add_mod p d
        have h2 := Nat.mod_lt p hd
        have h3 : d * (p / d + 1) ≤ d * k := Nat.mul_le_mul_left d (by omega)
        nlinarith
      · have h1 := Nat.mul_le_mul_left d hk.2
        have h2 := Nat.mul_div_le (p + L) d
        omega
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hm ⊢
      rcases hm with ⟨⟨h1, h2⟩, hdm⟩
      have hm_eq : d * (m / d) = m := Nat.mul_div_cancel' hdm
      refine ⟨?_, ?_⟩
      · by_contra hle
        push Not at hle
        have := Nat.mul_le_mul_left d hle
        have := Nat.mul_div_le p d
        omega
      · exact (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; omega)
    · intro k _
      exact Nat.mul_div_cancel_left k hd
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_filter] at hm
      exact Nat.mul_div_cancel' hm.2
  rw [← hbij, Nat.card_Ioc]

private lemma abs_card_dvd_sub_div_le_one (p L d : ℕ) (hd : 0 < d) :
    |((((Finset.Ioc p (p + L)).filter (fun m => d ∣ m)).card : ℝ) - (L : ℝ) / (d : ℝ))| ≤ 1 := by
  rw [card_filter_dvd_Ioc p L d hd]
  have hle : p / d ≤ (p + L) / d := Nat.div_le_div_right (Nat.le_add_right p L)
  rw [Nat.cast_sub hle]
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h1 : (d : ℝ) * (((p + L) / d : ℕ) : ℝ) + (((p + L) % d : ℕ) : ℝ) = (p : ℝ) + (L : ℝ) := by
    exact_mod_cast Nat.div_add_mod (p + L) d
  have h2 : (d : ℝ) * ((p / d : ℕ) : ℝ) + ((p % d : ℕ) : ℝ) = (p : ℝ) := by
    exact_mod_cast Nat.div_add_mod p d
  have hm1 : (0 : ℝ) ≤ (((p + L) % d : ℕ) : ℝ) := by positivity
  have hm1' : (((p + L) % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast Nat.mod_lt (p + L) hd
  have hm2 : (0 : ℝ) ≤ ((p % d : ℕ) : ℝ) := by positivity
  have hm2' : ((p % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast Nat.mod_lt p hd
  have hmul : (d : ℝ) * ((((p + L) / d : ℕ) : ℝ) - ((p / d : ℕ) : ℝ) - (L : ℝ) / (d : ℝ)) =
      ((p % d : ℕ) : ℝ) - (((p + L) % d : ℕ) : ℝ) := by
    have hne : (d : ℝ) ≠ 0 := ne_of_gt hdR
    have hmul' : (d : ℝ) * ((((p + L) / d : ℕ) : ℝ) - ((p / d : ℕ) : ℝ) - (L : ℝ) / (d : ℝ)) =
        (d : ℝ) * ((((p + L) / d : ℕ) : ℝ) - ((p / d : ℕ) : ℝ)) - (L : ℝ) := by
      field_simp
    linarith
  rw [abs_le]
  constructor <;> nlinarith

private lemma coprime_card_lower_bound (p L s : ℕ) (hs : 0 < s) :
    (L : ℝ) * (∏ q ∈ s.primeFactors, (1 - 1 / (q : ℝ))) - (2 : ℝ) ^ s.primeFactors.card ≤
      (((Finset.Ioc p (p + L)).filter (fun m => m.Coprime s)).card : ℝ) := by
  set P := s.primeFactors
  have hcard : (((Finset.Ioc p (p + L)).filter (fun m => m.Coprime s)).card : ℝ) =
      ∑ m ∈ Finset.Ioc p (p + L), (if m.Coprime s then (1 : ℝ) else 0) := by
    simp [Finset.sum_boole]
  have hind : ∀ m : ℕ, (if m.Coprime s then (1 : ℝ) else 0) =
      ∑ S ∈ P.powerset, (if (∏ q ∈ S, q) ∣ m then (-1 : ℝ) ^ S.card else 0) := by
    intro m
    have h1 : (if m.Coprime s then (1 : ℝ) else 0) =
        ∏ q ∈ P, (1 + if q ∣ m then (-1 : ℝ) else 0) := by
      by_cases hm : m.Coprime s
      · rw [if_pos hm]
        symm
        apply Finset.prod_eq_one
        intro q hq
        have hnd : ¬ q ∣ m := (coprime_iff_forall_primeFactors_not_dvd hs).mp hm q hq
        simp [hnd]
      · rw [if_neg hm]
        have hex : ∃ q ∈ P, q ∣ m := by
          by_contra hall
          push Not at hall
          exact hm ((coprime_iff_forall_primeFactors_not_dvd hs).mpr hall)
        rcases hex with ⟨q, hq, hqm⟩
        symm
        apply Finset.prod_eq_zero hq
        simp [hqm]
    rw [h1, Finset.prod_one_add]
    apply Finset.sum_congr rfl
    intro S hS
    have hSp : ∀ q ∈ S, q.Prime := fun q hq =>
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS hq)
    by_cases hdvd : (∏ q ∈ S, q) ∣ m
    · rw [if_pos hdvd]
      have hall := (prod_dvd_iff_forall_dvd hSp m).mp hdvd
      calc
        ∏ q ∈ S, (if q ∣ m then (-1 : ℝ) else 0) = ∏ _q ∈ S, (-1 : ℝ) := by
          apply Finset.prod_congr rfl
          intro q hq
          rw [if_pos (hall q hq)]
        _ = (-1 : ℝ) ^ S.card := by simp
    · rw [if_neg hdvd]
      have hex : ∃ q ∈ S, ¬ q ∣ m := by
        by_contra hall
        push Not at hall
        exact hdvd ((prod_dvd_iff_forall_dvd hSp m).mpr hall)
      rcases hex with ⟨q, hq, hqm⟩
      apply Finset.prod_eq_zero hq
      rw [if_neg hqm]
  have hsum : (((Finset.Ioc p (p + L)).filter (fun m => m.Coprime s)).card : ℝ) =
      ∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card *
        (((Finset.Ioc p (p + L)).filter (fun m => (∏ q ∈ S, q) ∣ m)).card : ℝ) := by
    rw [hcard]
    simp_rw [hind]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hmain : ∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card * ((L : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ)) =
      (L : ℝ) * (∏ q ∈ P, (1 - 1 / (q : ℝ))) := by
    have h2 : ∏ q ∈ P, (1 - 1 / (q : ℝ)) =
        ∑ S ∈ P.powerset, ∏ q ∈ S, (-(1 / (q : ℝ))) := by
      have : (fun q : ℕ => (1 : ℝ) - 1 / (q : ℝ)) = (fun q : ℕ => 1 + (-(1 / (q : ℝ)))) := by
        funext q; ring
      rw [this, Finset.prod_one_add]
    rw [h2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.prod_neg, Finset.prod_div_distrib, Finset.prod_const_one, Nat.cast_prod]
    ring
  rw [hsum, ← hmain]
  have herr : |∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card *
      ((((Finset.Ioc p (p + L)).filter (fun m => (∏ q ∈ S, q) ∣ m)).card : ℝ) -
        (L : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ))| ≤ (2 : ℝ) ^ P.card := by
    calc
      |∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card *
          ((((Finset.Ioc p (p + L)).filter (fun m => (∏ q ∈ S, q) ∣ m)).card : ℝ) -
            (L : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ))|
          ≤ ∑ S ∈ P.powerset, |(-1 : ℝ) ^ S.card *
            ((((Finset.Ioc p (p + L)).filter (fun m => (∏ q ∈ S, q) ∣ m)).card : ℝ) -
              (L : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _S ∈ P.powerset, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro S hS
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          have hdpos : 0 < ∏ q ∈ S, q := by
            apply Finset.prod_pos
            intro q hq
            exact (Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS hq)).pos
          exact abs_card_dvd_sub_div_le_one p L (∏ q ∈ S, q) hdpos
      _ = (2 : ℝ) ^ P.card := by
          simp [Finset.card_powerset]
  have hsplit : (∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card *
        (((Finset.Ioc p (p + L)).filter (fun m => (∏ q ∈ S, q) ∣ m)).card : ℝ)) -
      (∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card * ((L : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ))) =
      ∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card *
        ((((Finset.Ioc p (p + L)).filter (fun m => (∏ q ∈ S, q) ∣ m)).card : ℝ) -
          (L : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro S _
    ring
  have hle := (abs_le.mp herr).1
  linarith

private lemma prod_bound_primeFactors (s : ℕ) (hs : 0 < s) :
    (∏ q ∈ s.primeFactors, (2 * (q : ℝ)) / ((q : ℝ) - 1)) ^ 3 ≤ (70 : ℝ) ^ 3 * (s : ℝ) := by
  set P := s.primeFactors
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun q => q < 11), mul_pow]
  have hsmall : ∏ q ∈ P.filter (fun q => q < 11), (2 * (q : ℝ)) / ((q : ℝ) - 1) ≤ 70 := by
    have hsub : P.filter (fun q => q < 11) ⊆ ({2, 3, 5, 7} : Finset ℕ) := by
      intro q hq
      simp only [Finset.mem_filter] at hq
      have hp : q.Prime := Nat.prime_of_mem_primeFactors hq.1
      have hlt : q < 11 := hq.2
      interval_cases q <;> first | exact absurd hp (by decide) | simp
    have h1 : ∀ q ∈ ({2, 3, 5, 7} : Finset ℕ), (1 : ℝ) ≤ (2 * (q : ℝ)) / ((q : ℝ) - 1) := by
      intro q hq
      fin_cases hq <;> norm_num
    have hsmall_nn0 : 0 ≤ ∏ q ∈ P.filter (fun q => q < 11), (2 * (q : ℝ)) / ((q : ℝ) - 1) := by
      apply Finset.prod_nonneg
      intro q hq
      have hp : 2 ≤ q := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).two_le
      have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hp
      have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      positivity
    calc
      ∏ q ∈ P.filter (fun q => q < 11), (2 * (q : ℝ)) / ((q : ℝ) - 1)
          ≤ (∏ q ∈ ({2, 3, 5, 7} : Finset ℕ) \ P.filter (fun q => q < 11), (2 * (q : ℝ)) / ((q : ℝ) - 1)) *
            (∏ q ∈ P.filter (fun q => q < 11), (2 * (q : ℝ)) / ((q : ℝ) - 1)) := by
            have hge1 : 1 ≤ ∏ q ∈ ({2, 3, 5, 7} : Finset ℕ) \ P.filter (fun q => q < 11),
                (2 * (q : ℝ)) / ((q : ℝ) - 1) := by
              calc
                (1 : ℝ) = ∏ _q ∈ ({2, 3, 5, 7} : Finset ℕ) \ P.filter (fun q => q < 11), (1 : ℝ) := by
                  simp
                _ ≤ ∏ q ∈ ({2, 3, 5, 7} : Finset ℕ) \ P.filter (fun q => q < 11),
                    (2 * (q : ℝ)) / ((q : ℝ) - 1) :=
                  Finset.prod_le_prod (fun _ _ => by norm_num)
                    (fun q hq => h1 q (Finset.mem_sdiff.mp hq).1)
            nlinarith
      _ = ∏ q ∈ ({2, 3, 5, 7} : Finset ℕ), (2 * (q : ℝ)) / ((q : ℝ) - 1) :=
            Finset.prod_sdiff hsub
      _ = 70 := by norm_num
  have hsmall_nn : 0 ≤ ∏ q ∈ P.filter (fun q => q < 11), (2 * (q : ℝ)) / ((q : ℝ) - 1) := by
    apply Finset.prod_nonneg
    intro q hq
    have hp : 2 ≤ q := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).two_le
    have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hp
    have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    positivity
  have hsmall3 : (∏ q ∈ P.filter (fun q => q < 11), (2 * (q : ℝ)) / ((q : ℝ) - 1)) ^ 3 ≤ (70 : ℝ) ^ 3 :=
    pow_le_pow_left₀ hsmall_nn hsmall 3
  have hlarge : (∏ q ∈ P.filter (fun q => ¬ q < 11), (2 * (q : ℝ)) / ((q : ℝ) - 1)) ^ 3 ≤ (s : ℝ) := by
    rw [← Finset.prod_pow]
    calc
      ∏ q ∈ P.filter (fun q => ¬ q < 11), ((2 * (q : ℝ)) / ((q : ℝ) - 1)) ^ 3
          ≤ ∏ q ∈ P.filter (fun q => ¬ q < 11), (q : ℝ) := by
            apply Finset.prod_le_prod
            · intro q hq
              have hge : 11 ≤ q := not_lt.mp (Finset.mem_filter.mp hq).2
              have hqR : (11 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hge
              have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
              positivity
            · intro q hq
              have hge : 11 ≤ q := not_lt.mp (Finset.mem_filter.mp hq).2
              have hqR : (11 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hge
              have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
              have hden : (0 : ℝ) < ((q : ℝ) - 1) ^ 3 := by positivity
              rw [div_pow, div_le_iff₀ hden]
              have hpoly : (q : ℝ) * ((q : ℝ) - 1) ^ 3 - (2 * (q : ℝ)) ^ 3 =
                  (q : ℝ) * ((q : ℝ) ^ 2 * ((q : ℝ) - 11) + (3 * (q : ℝ) - 1)) := by ring
              have hnn1 : 0 ≤ (q : ℝ) ^ 2 * ((q : ℝ) - 11) := by positivity
              have hnn2 : 0 ≤ 3 * (q : ℝ) - 1 := by linarith
              have hnn3 : 0 ≤ (q : ℝ) * ((q : ℝ) ^ 2 * ((q : ℝ) - 11) + (3 * (q : ℝ) - 1)) := by
                nlinarith
              linarith
      _ = ((∏ q ∈ P.filter (fun q => ¬ q < 11), q : ℕ) : ℝ) := by rw [Nat.cast_prod]
      _ ≤ ((∏ q ∈ P, q : ℕ) : ℝ) := by
            exact_mod_cast Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ P)
              (fun q hq _ => (Nat.prime_of_mem_primeFactors hq).one_le)
      _ ≤ (s : ℝ) := by
            exact_mod_cast Nat.le_of_dvd hs (Nat.prod_primeFactors_dvd s)
  have hlarge_nn : 0 ≤ (∏ q ∈ P.filter (fun q => ¬ q < 11), (2 * (q : ℝ)) / ((q : ℝ) - 1)) ^ 3 := by
    apply pow_nonneg
    apply Finset.prod_nonneg
    intro q hq
    have hge : 11 ≤ q := not_lt.mp (Finset.mem_filter.mp hq).2
    have hqR : (11 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hge
    have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    positivity
  exact mul_le_mul hsmall3 hlarge hlarge_nn (by positivity)

private lemma next_two_le_add_L {p s L : ℕ} (hs : 0 < s)
    (hL : 3 * (∏ q ∈ s.primeFactors, (2 * (q : ℝ)) / ((q : ℝ) - 1)) ≤ (L : ℝ)) :
    next p s ≤ p + L ∧ next (next p s) s ≤ p + L := by
  set P := s.primeFactors
  have hprod_pos : 0 < ∏ q ∈ P, (1 - 1 / (q : ℝ)) := by
    apply Finset.prod_pos
    intro q hq
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le
    have : 1 / (q : ℝ) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    linarith
  have hprod_inv : (∏ q ∈ P, (2 * (q : ℝ)) / ((q : ℝ) - 1)) * (∏ q ∈ P, (1 - 1 / (q : ℝ))) =
      (2 : ℝ) ^ P.card := by
    rw [← Finset.prod_mul_distrib]
    calc
      ∏ q ∈ P, ((2 * (q : ℝ)) / ((q : ℝ) - 1) * (1 - 1 / (q : ℝ))) = ∏ _q ∈ P, (2 : ℝ) := by
        apply Finset.prod_congr rfl
        intro q hq
        have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le
        have hq0 : (q : ℝ) ≠ 0 := by linarith
        have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
        field_simp
      _ = (2 : ℝ) ^ P.card := by simp
  have hmul : 3 * (2 : ℝ) ^ P.card ≤ (L : ℝ) * (∏ q ∈ P, (1 - 1 / (q : ℝ))) := by
    calc
      3 * (2 : ℝ) ^ P.card = 3 * (∏ q ∈ P, (2 * (q : ℝ)) / ((q : ℝ) - 1)) *
          (∏ q ∈ P, (1 - 1 / (q : ℝ))) := by rw [← hprod_inv]; ring
      _ ≤ (L : ℝ) * (∏ q ∈ P, (1 - 1 / (q : ℝ))) :=
          mul_le_mul_of_nonneg_right hL (le_of_lt hprod_pos)
  have hcardR : (2 : ℝ) ≤ (((Finset.Ioc p (p + L)).filter (fun m => m.Coprime s)).card : ℝ) := by
    have hlb := coprime_card_lower_bound p L s hs
    have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ P.card := one_le_pow₀ (by norm_num)
    linarith
  have hcard : 2 ≤ ((Finset.Ioc p (p + L)).filter (fun m => m.Coprime s)).card := by
    exact_mod_cast hcardR
  set F := (Finset.Ioc p (p + L)).filter (fun m => m.Coprime s)
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  set m₁ := F.min' hFne
  have hm₁ : m₁ ∈ F := Finset.min'_mem F hFne
  have hF2ne : (F.erase m₁).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hm₁]
    omega
  set m₂ := (F.erase m₁).min' hF2ne
  have hm₂' : m₂ ∈ F.erase m₁ := Finset.min'_mem (F.erase m₁) hF2ne
  have hm₂ : m₂ ∈ F := Finset.mem_of_mem_erase hm₂'
  have hne : m₂ ≠ m₁ := Finset.ne_of_mem_erase hm₂'
  simp only [F, Finset.mem_filter, Finset.mem_Ioc] at hm₁ hm₂
  have hxm₁ : next p s ≤ m₁ := Nat.sInf_le ⟨hm₁.1.1, hm₁.2⟩
  have hm₁x : m₁ ≤ next p s := by
    apply Finset.min'_le F (next p s)
    simp only [F, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨lt_next p s hs, le_trans hxm₁ hm₁.1.2⟩, next_coprime p s hs⟩
  have hx_eq : next p s = m₁ := le_antisymm hxm₁ hm₁x
  have hm₁_lt_m₂ : m₁ < m₂ := lt_of_le_of_ne (Finset.min'_le F m₂ (Finset.mem_of_mem_erase hm₂')) hne.symm
  have hym₂ : next (next p s) s ≤ m₂ := by
    rw [hx_eq]
    exact Nat.sInf_le ⟨hm₁_lt_m₂, hm₂.2⟩
  exact ⟨le_trans hxm₁ hm₁.1.2, le_trans hym₂ hm₂.1.2⟩

/-! ### Part 4: Telescoping tail bound and convergence -/

private noncomputable def r (k : ℕ) : ℝ :=
  ((state k).1 : ℝ) / (2 : ℝ) ^ (k + 3)

private lemma r_monotone : Monotone r := by
  apply monotone_nat_of_le_succ
  intro k
  simp only [r]
  have hlt : (2 : ℝ) * ((state k).1 : ℝ) < ((state (k + 1)).1 : ℝ) := by
    exact_mod_cast state_fst_step_gt k
  have hpow : (2 : ℝ) ^ (k + 1 + 3) = 2 * (2 : ℝ) ^ (k + 3) := by
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ, mul_comm]
  rw [hpow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 3) := by positivity
  nlinarith

private noncomputable def tailBound (k : ℕ) : ℝ :=
  match k % 3 with
  | 0 => (280 : ℝ) / (4 : ℝ) ^ (k / 3)
  | 1 => (175 : ℝ) / (4 : ℝ) ^ (k / 3)
  | _ => (245 : ℝ) / (2 * (4 : ℝ) ^ (k / 3))

private lemma tailBound_nonneg (k : ℕ) : 0 ≤ tailBound k := by
  unfold tailBound
  split <;> positivity

private lemma tailBound_step (k : ℕ) :
    (420 : ℝ) * (2 : ℝ) ^ ((k + 7) / 3) / (2 : ℝ) ^ (k + 4) =
      tailBound k - tailBound (k + 1) := by
  set j := k / 3
  have hk : k = 3 * j + k % 3 := (Nat.div_add_mod k 3).symm
  have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have hkm : k = 3 * j := by omega
    have h1m : (k + 1) % 3 = 1 := by omega
    have h1d : (k + 1) / 3 = j := by omega
    have h7d : (k + 7) / 3 = j + 2 := by omega
    simp only [tailBound, h0, h1m, h1d, h7d]
    have hpow1 : (2 : ℝ) ^ (k + 4) = 16 * (2 : ℝ) ^ j * (4 : ℝ) ^ j := by
      rw [hkm, show 3 * j + 4 = j + 2 * j + 4 by omega, pow_add, pow_add, pow_mul]
      norm_num
      ring
    have hpow2 : (2 : ℝ) ^ (j + 2) = 4 * (2 : ℝ) ^ j := by rw [pow_add]; norm_num; ring
    rw [hpow1, hpow2]
    have hpos1 : (2 : ℝ) ^ j ≠ 0 := by positivity
    have hpos2 : (4 : ℝ) ^ j ≠ 0 := by positivity
    field_simp
    ring
  · have hkm : k = 3 * j + 1 := by omega
    have h1m : (k + 1) % 3 = 2 := by omega
    have h1d : (k + 1) / 3 = j := by omega
    have h7d : (k + 7) / 3 = j + 2 := by omega
    simp only [tailBound, h1, h1m, h1d, h7d]
    have hpow1 : (2 : ℝ) ^ (k + 4) = 32 * (2 : ℝ) ^ j * (4 : ℝ) ^ j := by
      rw [hkm, show 3 * j + 1 + 4 = j + 2 * j + 5 by omega, pow_add, pow_add, pow_mul]
      norm_num
      ring
    have hpow2 : (2 : ℝ) ^ (j + 2) = 4 * (2 : ℝ) ^ j := by rw [pow_add]; norm_num; ring
    rw [hpow1, hpow2]
    have hpos1 : (2 : ℝ) ^ j ≠ 0 := by positivity
    have hpos2 : (4 : ℝ) ^ j ≠ 0 := by positivity
    field_simp
    ring
  · have hkm : k = 3 * j + 2 := by omega
    have h1m : (k + 1) % 3 = 0 := by omega
    have h1d : (k + 1) / 3 = j + 1 := by omega
    have h7d : (k + 7) / 3 = j + 3 := by omega
    simp only [tailBound, h2, h1m, h1d, h7d]
    have hpow1 : (2 : ℝ) ^ (k + 4) = 64 * (2 : ℝ) ^ j * (4 : ℝ) ^ j := by
      rw [hkm, show 3 * j + 2 + 4 = j + 2 * j + 6 by omega, pow_add, pow_add, pow_mul]
      norm_num
      ring
    have hpow2 : (2 : ℝ) ^ (j + 3) = 8 * (2 : ℝ) ^ j := by rw [pow_add]; norm_num; ring
    have hpow3 : (4 : ℝ) ^ (j + 1) = 4 * (4 : ℝ) ^ j := by rw [pow_succ]; ring
    rw [hpow1, hpow2, hpow3]
    have hpos1 : (2 : ℝ) ^ j ≠ 0 := by positivity
    have hpos2 : (4 : ℝ) ^ j ≠ 0 := by positivity
    field_simp
    ring

private lemma r_step_bound (k : ℕ) (hr : r k < 2) :
    r (k + 1) - r k ≤ tailBound k - tailBound (k + 1) := by
  have ha_lt : (state k).1 < 2 ^ (k + 4) := by
    have hR : ((state k).1 : ℝ) < (2 : ℝ) ^ (k + 4) := by
      simp only [r] at hr
      have hpow : (2 : ℝ) ^ (k + 4) = 2 * (2 : ℝ) ^ (k + 3) := by
        rw [show k + 4 = (k + 3) + 1 by omega, pow_succ, mul_comm]
      rw [div_lt_iff₀ (by positivity)] at hr
      linarith
    exact_mod_cast hR
  have hs_le : (state k).2 ≤ 2 * (state k).1 := (state_invariants k).2.2
  have hs_lt : (state k).2 < 2 ^ (k + 5) := by
    have : 2 ^ (k + 5) = 2 * 2 ^ (k + 4) := by
      rw [show k + 5 = (k + 4) + 1 by omega, pow_succ, mul_comm]
    omega
  have hs_pos : 0 < (state k).2 := (state_invariants k).2.1
  set L := 210 * 2 ^ ((k + 7) / 3)
  have hL : 3 * (∏ q ∈ (state k).2.primeFactors, (2 * (q : ℝ)) / ((q : ℝ) - 1)) ≤ (L : ℝ) := by
    have h3 := prod_bound_primeFactors (state k).2 hs_pos
    have hpow3 : ((state k).2 : ℝ) ≤ ((2 : ℝ) ^ ((k + 7) / 3)) ^ 3 := by
      have hsR : ((state k).2 : ℝ) ≤ (2 : ℝ) ^ (k + 5) := by exact_mod_cast le_of_lt hs_lt
      have hexp : k + 5 ≤ 3 * ((k + 7) / 3) := by omega
      calc
        ((state k).2 : ℝ) ≤ (2 : ℝ) ^ (k + 5) := hsR
        _ ≤ (2 : ℝ) ^ (3 * ((k + 7) / 3)) :=
            pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
        _ = ((2 : ℝ) ^ ((k + 7) / 3)) ^ 3 := by rw [mul_comm, pow_mul]
    have hcube : (∏ q ∈ (state k).2.primeFactors, (2 * (q : ℝ)) / ((q : ℝ) - 1)) ^ 3 ≤
        (70 * (2 : ℝ) ^ ((k + 7) / 3)) ^ 3 := by
      rw [mul_pow]
      exact le_trans h3 (mul_le_mul_of_nonneg_left hpow3 (by positivity))
    have hnn : 0 ≤ ∏ q ∈ (state k).2.primeFactors, (2 * (q : ℝ)) / ((q : ℝ) - 1) := by
      apply Finset.prod_nonneg
      intro q hq
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le
      have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      positivity
    have hle := le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hcube
    have hLR : (L : ℝ) = 3 * (70 * (2 : ℝ) ^ ((k + 7) / 3)) := by
      simp only [L]
      push_cast
      ring
    linarith
  have hxy := next_two_le_add_L (p := (state k).1) hs_pos hL
  have hstep : (state (k + 1)).1 ≤ 2 * (state k).1 + 2 * L := by
    simp only [state, step_eq]
    omega
  rw [← tailBound_step k]
  simp only [r]
  have hstepR : ((state (k + 1)).1 : ℝ) ≤ 2 * ((state k).1 : ℝ) + 2 * (L : ℝ) := by
    exact_mod_cast hstep
  have h2L : 2 * (L : ℝ) = (420 : ℝ) * (2 : ℝ) ^ ((k + 7) / 3) := by
    simp only [L]
    push_cast
    ring
  have hpow : (2 : ℝ) ^ (k + 1 + 3) = (2 : ℝ) ^ (k + 4) := by congr 1
  have hpow' : (2 : ℝ) ^ (k + 4) = 2 * (2 : ℝ) ^ (k + 3) := by
    rw [show k + 4 = (k + 3) + 1 by omega, pow_succ, mul_comm]
  rw [hpow]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 4) := by positivity
  have hsub : ((state (k + 1)).1 : ℝ) / (2 : ℝ) ^ (k + 4) -
      ((state k).1 : ℝ) / (2 : ℝ) ^ (k + 3) =
      (((state (k + 1)).1 : ℝ) - 2 * ((state k).1 : ℝ)) / (2 : ℝ) ^ (k + 4) := by
    rw [hpow']
    have : (2 : ℝ) ^ (k + 3) ≠ 0 := by positivity
    field_simp
  rw [hsub]
  apply div_le_div_of_nonneg_right _ (le_of_lt hpos)
  linarith

private lemma r_123_val :
    r 123 = (83993546975791088707907013798481625898 : ℝ) / (2 : ℝ) ^ 126 := by
  simp only [r, state_123]
  norm_num

private lemma tailBound_123_val :
    tailBound 123 = (280 : ℝ) / (4 : ℝ) ^ 41 := by
  simp only [tailBound]

private lemma r_123_add_tail_lt_two : r 123 + tailBound 123 < 2 := by
  rw [r_123_val, tailBound_123_val]
  norm_num

private lemma r_tail_induction (m : ℕ) :
    r (123 + m) + tailBound (123 + m) ≤ r 123 + tailBound 123 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hr : r (123 + m) < 2 := by
      have htb := tailBound_nonneg (123 + m)
      have h2 := r_123_add_tail_lt_two
      linarith
    have hstep := r_step_bound (123 + m) hr
    rw [show 123 + (m + 1) = (123 + m) + 1 by omega]
    linarith

private lemma r_le_upper (k : ℕ) : r k ≤ r 123 + tailBound 123 := by
  by_cases hk : k ≤ 123
  · have h1 := r_monotone hk
    have h2 := tailBound_nonneg 123
    linarith
  · have hk' : 123 ≤ k := by omega
    have h1 := r_tail_induction (k - 123)
    rw [show 123 + (k - 123) = k by omega] at h1
    have h2 := tailBound_nonneg k
    linarith

private lemma a_shift (k : ℕ) :
    ((a (k + 2) : ℝ) / (2 : ℝ) ^ ((k + 2) + 1)) = r k := by
  simp only [a, r]
  cases k with
  | zero =>
    simp [state]
  | succ k =>
    have h1 : k + 1 + 2 ≠ 1 := by omega
    simp [h1]

end OMA_oeis_a131357_proof

open OMA_oeis_a131357_proof OMA.S_oeis_a131357 Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_oeis_a131357.main := by
  have hbdd : BddAbove (Set.range r) := by
    refine ⟨r 123 + tailBound 123, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact r_le_upper k
  refine ⟨⨆ k, r k, ?_, ?_⟩
  · rw [abs_le]
    have hlo : (0.9873393997556885598467 : ℝ) - (1 : ℝ) / 10 ^ 22 ≤ r 123 := by
      rw [r_123_val]
      norm_num
    have hhi : r 123 + tailBound 123 ≤ (0.9873393997556885598467 : ℝ) + (1 : ℝ) / 10 ^ 22 := by
      rw [r_123_val, tailBound_123_val]
      norm_num
    have hc_lo : r 123 ≤ ⨆ k, r k := le_ciSup hbdd 123
    have hc_hi : (⨆ k, r k) ≤ r 123 + tailBound 123 := ciSup_le r_le_upper
    constructor <;> linarith
  · rw [← Filter.tendsto_add_atTop_iff_nat 2]
    have hfun : (fun k : ℕ => (a (k + 2) : ℝ) / (2 : ℝ) ^ ((k + 2) + 1)) = r := by
      funext k
      exact a_shift k
    rw [hfun]
    exact tendsto_atTop_ciSup r_monotone hbdd

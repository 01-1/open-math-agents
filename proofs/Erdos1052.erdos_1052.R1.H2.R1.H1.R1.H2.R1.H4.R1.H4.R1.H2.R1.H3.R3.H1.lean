import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3

/-!
A unitary-perfect number with 257 as its unique repeated odd prime satisfies a
multiplicative balance. Once its exponent of 2 is at least 24, the simple-prime
abundancy must lie in a small interval below 2. A finite tree of successor
divisibility constraints exhausts the prime sets allowed by this branch.

CurioSAI Lab, parton69, Codex, gpt-6.2-astra. The proof specializes the group's
published threshold-24 calculation. It uses the registered factor-balance
identities, the path estimate from the fixed-core argument of SlipstreamAI,
and the branch isolated by Tomabana in the parent reduction.
-/

namespace OMA.UnitarySearch

/-- Enumerate p-powers up to both an absolute size limit and an exponent limit. -/
def cappedPowers (p hi cap : ℕ) : List ℕ :=
  (List.range (min cap (Nat.log p hi) + 1)).map (p ^ ·)

theorem cappedPowers_complete {p hi cap e : ℕ} (hp : 1 < p)
    (he : e ≤ cap) (hu : p^e ≤ hi) : p^e ∈ cappedPowers p hi cap := by
  exact List.mem_map.mpr ⟨e,List.mem_range.mpr (Nat.lt_succ_of_le
    (le_min he (Nat.le_log_of_pow_le hp hu))),rfl⟩

def smoothCapped (cap : ℕ → ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => [1]
  | p :: ps, hi => (cappedPowers p hi (cap p)).flatMap fun u =>
      (smoothCapped cap ps (hi / u)).map (u * ·)

theorem smoothCapped_complete {F : List ℕ} {cap : ℕ → ℕ} {x hi : ℕ}
    (hx : 0 < x) (hu : x ≤ hi) (hs : ∀ p, p.Prime → p ∣ x → p ∈ F)
    (hc : ∀ p ∈ F, x.factorization p ≤ cap p) : x ∈ smoothCapped cap F hi := by
  induction F generalizing x hi with
  | nil =>
      have hx1 : x=1 := by
        by_contra h
        obtain ⟨p,hp,hpx⟩ := Nat.exists_prime_and_dvd h
        simpa using hs p hp hpx
      simp [smoothCapped,hx1]
  | cons p ps ih =>
      let u := p ^ x.factorization p
      let v := x / u
      have huv : u*v=x := Nat.ordProj_mul_ordCompl_eq_self x p
      have hv : 0<v := Nat.ordCompl_pos p hx.ne'
      have hvx : v ∣ x := Nat.ordCompl_dvd x p
      have hsup (r : ℕ) (hr : r.Prime) (hrv : r ∣ v) : r ∈ ps := by
        rcases List.mem_cons.mp (hs r hr (hrv.trans hvx)) with he | h
        · subst r
          exact (Nat.not_dvd_ordCompl hr hx.ne' hrv).elim
        · exact h
      have hu1 : 0<u := Nat.ordProj_pos x p
      have hub : u ≤ hi := (Nat.ordProj_le p hx.ne').trans hu
      have hmem : u ∈ cappedPowers p hi (cap p) := by
        by_cases hp : p.Prime
        · exact cappedPowers_complete hp.one_lt (hc p (by simp)) hub
        · have he : x.factorization p = 0 := Nat.factorization_eq_zero_of_not_prime _ hp
          exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega),by simp [u,he]⟩
      refine List.mem_flatMap.mpr ⟨u,hmem,List.mem_map.mpr ⟨v,ih hv ?_ hsup ?_,huv⟩⟩
      · exact (Nat.le_div_iff_mul_le hu1).mpr (by simpa [mul_comm,huv] using hu)
      · intro r hr
        exact ((Nat.factorization_le_iff_dvd hv.ne' hx.ne').mpr hvx r).trans
          (hc r (List.mem_cons_of_mem p hr))

end OMA.UnitarySearch

/- Tail estimate for roots of successor chains whose prime support is contained in {2,z}. -/
namespace OMA.UnitaryForest

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (zleaf_bound B_nonneg tail_bound)

def B (p : ℕ) : ℚ := ((p : ℚ) + 1) / (p - 1)

theorem pure_tail {z N J : ℕ} (hz : 4 ≤ z) (hN : 4 ≤ N) (hJ : 1 ≤ J) (L : Finset ℕ)
    (hge : ∀ q ∈ L, N ≤ q)
    (hl : ∀ q ∈ L, ∃ k j : ℕ, 1 ≤ k ∧ q + 1 = 2^k * z^j) :
    ∏ q ∈ L, B q ≤ (((N : ℚ) + 1) / (N - 3))^J * ((z : ℚ)^J / (z^J - 3)) := by
  classical
  choose! K E hK hKE using hl
  let S := L.filter (fun q => E q < J)
  let T := L.filter (fun q => ¬ E q < J)
  have hnonneg (q : ℕ) (hq : q ∈ L) : 0 ≤ B q :=
    B_nonneg (by have := hge q hq; omega)
  have hNq : (4 : ℚ) ≤ N := by exact_mod_cast hN
  have hT : ∏ q ∈ T, B q ≤ (z : ℚ)^J / (z^J - 3) := by
    apply zleaf_bound hz J hJ
    intro q hq
    obtain ⟨hqL,he⟩ := Finset.mem_filter.mp hq
    exact ⟨K q, E q, hK q hqL, by omega, hKE q hqL⟩
  have hS : ∏ q ∈ S, B q ≤ (((N : ℚ) + 1) / (N - 3))^J := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := E) (t := Finset.range J)
       (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)]
    calc _ ≤ ∏ _j ∈ Finset.range J, (((N : ℚ) + 1) / (N - 3)) := by
          apply Finset.prod_le_prod
          · intro j hj
            apply Finset.prod_nonneg
            intro p hp
            exact hnonneg p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
          · intro j hj
            apply tail_bound _ _ N rfl hN
            · intro p hp
              exact hge p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
            · intro p hp q hq hpq
              obtain ⟨hpS,hpj⟩ := Finset.mem_filter.mp hp
              obtain ⟨hqS,hqj⟩ := Finset.mem_filter.mp hq
              have h1 := hKE p (Finset.mem_filter.mp hpS).1
              have h2 := hKE q (Finset.mem_filter.mp hqS).1
              rw [hpj] at h1
              rw [hqj] at h2
              have hk : K p < K q := by
                by_contra! h
                have := Nat.mul_le_mul_right (z^j) (Nat.pow_le_pow_right (by decide : 0 < 2) h)
                omega
              have hh := Nat.mul_le_mul_right (z^j)
                (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hk))
              rw [pow_succ, mul_right_comm, ← h1] at hh
              omega
         _ = _ := by rw [Finset.prod_const, Finset.card_range]
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => E q < J)]
  exact mul_le_mul hS hT (Finset.prod_nonneg fun p hp => hnonneg p (Finset.mem_filter.mp hp).1)
    (pow_nonneg (div_nonneg (by linarith) (by linarith)) _)

end OMA.UnitaryForest

/- Weighted successor-forest estimates. The path charging argument adapts the finite-state
procedure of @SlipstreamAI (#40220) to an unbounded exponent at the exceptional odd prime. -/
namespace OMA.UnitaryForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (path_bound exists_child two_mul_le B_step B_anti B_nonneg one_add_le_B
   two_pow_mul_pow_of_odd_primes_eq)

def weight (p : ℕ) : ℚ := 1 + 1/(p : ℚ)
def opens (X : List ℕ) : List ℕ := X.filter (fun c => X.all fun q => (q+1)%c != 0)
def score (X : List ℕ) : ℚ := (X.map weight).prod

structure Ctx (P : Finset ℕ) (z : ℕ) : Prop where
  hz : z.Prime
  big : 4 ≤ z
  primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  close : ∀ c, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, c ∣ p+1 → c ∈ P
  unique : ∀ c, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ∀ q ∈ P, c ∣ p+1 → c ∣ q+1 → p=q
  square : ∀ c, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ¬ c*c ∣ p+1

structure St (P : Finset ℕ) (X : List ℕ) (N : ℕ) : Prop where
  subset : ∀ p ∈ X, p ∈ P
  nd : X.Nodup
  complete : ∀ p ∈ P, p<N → p ∈ X

theorem open_of_child {P : Finset ℕ} {z N : ℕ} (C : Ctx P z) {X : List ℕ}
    (S : St P X N) {c p : ℕ} (hcx : c ∈ X) (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ≠ z)
    (hp : p ∈ P) (hpx : p ∉ X) (hd : c ∣ p+1) : c ∈ opens X := by
  apply List.mem_filter.mpr
  refine ⟨hcx, List.all_eq_true.mpr ?_⟩
  intro q hq
  simp only [bne_iff_ne]
  exact fun h => hpx ((C.unique c hc hc2 hcz p hp q (S.subset q hq) hd
    (Nat.dvd_of_mod_eq_zero h)) ▸ hq)

theorem rem_bound {P : Finset ℕ} {z N J : ℕ} (C : Ctx P z) {X : List ℕ}
    (S : St P X N) (hN : 4 ≤ N) (hJ : 1 ≤ J) :
    ∏ p ∈ P.filter (fun p => p ∉ X), weight p ≤
      B N ^ (opens X).length * ((((N : ℚ)+1)/(N-3))^J * ((z : ℚ)^J/(z^J-3))) := by
  classical
  obtain ⟨g,hg⟩ := exists_child ({z} : Finset ℕ)
  let Q := P.filter (fun p => p ∉ X)
  have inP {q : ℕ} (hq : q ∈ Q) := (Finset.mem_filter.mp hq).1
  have outX {q : ℕ} (hq : q ∈ Q) := (Finset.mem_filter.mp hq).2
  have bigQ {q : ℕ} (hq : q ∈ Q) : N ≤ q := by
    by_contra! h
    exact outX hq (S.complete _ (inP hq) h)
  have child {p : ℕ} (hp : p ∈ Q) (h1 : g p ≠ 1) :
      (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ z ∧ g p ∈ P ∧ 2*g p ≤ p+1 := by
    obtain ⟨hc,h2,hz⟩ := (hg p).2.2.1 h1
    have hz' : g p ≠ z := fun h => hz (Finset.mem_singleton.mpr h)
    exact ⟨hc,h2,hz', C.close _ hc h2 hz' _ (inP hp) (hg p).1,
      two_mul_le hc h2 (C.primes _ (inP hp)).1 (C.primes _ (inP hp)).2 (hg p).1⟩
  have nonone {p : ℕ} (hp : g p ∈ Q) : g p ≠ 1 := (C.primes _ (inP hp)).1.ne_one
  have path := path_bound g B Q.card Q rfl
    (fun q hq => (C.primes q (inP hq)).1.pos)
    (fun q hq hgp => by have hc := child hq (nonone hgp); have := hc.1.two_le; omega)
    (fun p hp q hq hgp he => by
      obtain ⟨hc,h2,hz,-⟩ := child hp (nonone hgp)
      exact C.unique _ hc h2 hz _ (inP hp) _ (inP hq) (hg p).1 (he ▸ (hg q).1))
    (fun q hq => one_add_le_B (C.primes _ (inP hq)).1.two_le)
    (fun q hq hgp => by
      obtain ⟨hc,-,-,-,h2⟩ := child hq (nonone hgp)
      exact B_step hc.two_le h2)
  let R := Q.filter (fun q => g q ∉ Q)
  let A := R.filter (fun q => g q ≠ 1)
  let F := R.filter (fun q => ¬g q ≠ 1)
  have inQ {q : ℕ} (hq : q ∈ R) := (Finset.mem_filter.mp hq).1
  have childOpen {q : ℕ} (hq : q ∈ A) : g q ∈ opens X := by
    obtain ⟨hr,h1⟩ := Finset.mem_filter.mp hq
    have hqQ := inQ hr
    obtain ⟨hc,h2,hz,hp,-⟩ := child hqQ h1
    have hx : g q ∈ X := by
      by_contra h
      exact (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mpr ⟨hp,h⟩)
    exact open_of_child C S hx hc h2 hz (inP hqQ) (outX hqQ) (hg q).1
  have hcard : A.card ≤ (opens X).length := by
    apply (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans
      (List.toFinset_card_le _)
    · intro q hq
      exact List.mem_toFinset.mpr (childOpen hq)
    · intro p hp q hq he
      obtain ⟨hpR,h1⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqR,-⟩ := Finset.mem_filter.mp hq
      obtain ⟨hc,h2,hz,-⟩ := child (inQ hpR) h1
      exact C.unique _ hc h2 hz _ (inP (inQ hpR)) _ (inP (inQ hqR)) (hg p).1 (he ▸ (hg q).1)
  have hBN : 1 ≤ B N := by
    have : (4 : ℚ) ≤ N := by exact_mod_cast hN
    rw [B,le_div_iff₀ (by linarith)]
    linarith
  have hA : ∏ q ∈ A, B q ≤ B N^(opens X).length := by
    refine le_trans ?_ (pow_le_pow_right₀ hBN hcard)
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro q hq
      exact B_nonneg (C.primes _ (inP (inQ (Finset.mem_filter.mp hq).1))).1.pos
    · intro q hq
      exact B_anti (by omega) (bigQ (inQ (Finset.mem_filter.mp hq).1))
  have hF := pure_tail C.big hN hJ F (fun q hq => bigQ (inQ (Finset.mem_filter.mp hq).1)) (by
    intro q hq
    obtain ⟨hqR,h1⟩ := Finset.mem_filter.mp hq
    obtain ⟨k,j,he⟩ := two_pow_mul_pow_of_odd_primes_eq (z:=z) (M:=q+1) (by omega)
      (fun c hc hc2 hd => Finset.mem_singleton.mp ((hg q).2.1 (not_not.mp h1) c hc hc2 hd))
    refine ⟨k,j,?_,he⟩
    by_contra! h
    have hk : k=0 := by omega
    rw [hk,pow_zero,one_mul] at he
    have hodd := (C.primes _ (inP (inQ hqR))).1.odd_of_ne_two (C.primes _ (inP (inQ hqR))).2
    have hzo := (C.hz.odd_of_ne_two (by have := C.big; omega)).pow (n:=j)
    obtain ⟨u,hu⟩ := hodd
    obtain ⟨v,hv⟩ := hzo
    omega)
  apply path.trans
  change ∏ q ∈ R, B q ≤ _
  rw [← Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)]
  exact mul_le_mul hA hF (Finset.prod_nonneg fun q hq =>
    B_nonneg (C.primes _ (inP (inQ (Finset.mem_filter.mp hq).1))).1.pos)
    (pow_nonneg (zero_le_one.trans hBN) _)

theorem split_score {P : Finset ℕ} {X : List ℕ} {N : ℕ} (S : St P X N) :
    (∏ p ∈ P, weight p) = score X * ∏ p ∈ P.filter (fun p => p ∉ X), weight p := by
  have e : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext p
    exact ⟨fun h => List.mem_toFinset.mpr (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨S.subset _ (List.mem_toFinset.mp h),List.mem_toFinset.mp h⟩⟩
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X), e, List.prod_toFinset _ S.nd]
  rfl

end OMA.UnitaryForest

/- A finite certificate for successor-chain exclusions. Computational checks are kernel reductions. -/
namespace OMA.UnitaryForest
open OMA.UnitarySearch (smoothCapped smoothCapped_complete)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

def winOk (z : ℕ) (eligible : ℕ → Bool) (X : List ℕ) (N U : ℕ) : Bool :=
  decide (U < 2*N) && (smoothCapped (fun p => if p=2 ∨ p=z then Nat.log 2 U else 1)
    (2::z::opens X) U).all (fun d =>
      let p := d-1
      p<N || U≤p || p ∈ X || !eligible p || p.minFac != p)

theorem window {z N U : ℕ} {P : Finset ℕ} (C : Ctx P z) {eligible : ℕ → Bool}
    (had : ∀ p ∈ P, eligible p = true) {X : List ℕ} (S : St P X N)
    (h : winOk z eligible X N U = true) : St P X U := by
  refine ⟨S.subset,S.nd,?_⟩
  intro p hp hpU
  by_contra hx
  simp only [winOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hU,h⟩ := h
  have support {c : ℕ} (hc : c.Prime) (hd : c ∣ p+1) :
      c ∈ 2::z::opens X := by
    by_cases hc2 : c=2
    · simp [hc2]
    by_cases hcz : c=z
    · simp [hcz]
    have hcp := C.close c hc hc2 hcz p hp hd
    have hd2 := two_mul_le hc hc2 (C.primes p hp).1 (C.primes p hp).2 hd
    have hcx := S.complete _ hcp (by omega)
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (open_of_child C S hcx hc hc2 hcz hp hx hd))
  have he : ∀ c ∈ 2::z::opens X, (p+1).factorization c ≤
      if c=2 ∨ c=z then Nat.log 2 U else 1 := by
    intro c _
    split_ifs with hs
    · have hcp : c.Prime := by rcases hs with rfl | rfl <;> first | exact Nat.prime_two | exact C.hz
      apply Nat.le_log_of_pow_le (by decide)
      exact (Nat.pow_le_pow_left hcp.two_le _).trans
        ((Nat.ordProj_le c (by omega : p+1 ≠ 0)).trans (by omega))
    · by_cases hcp : c.Prime
      · by_contra! hbad
        have h2 := (hcp.pow_dvd_iff_le_factorization (by omega : p+1 ≠ 0)).mpr
          (by omega : 2 ≤ (p+1).factorization c)
        exact C.square c hcp (fun e => hs (Or.inl e)) (fun e => hs (Or.inr e)) _ hp
          (by simpa [pow_two] using h2)
      · simp [Nat.factorization_eq_zero_of_not_prime _ hcp]
  have check := h (p+1) (smoothCapped_complete (by omega) (by omega) (fun _ => support) he)
  have hn : ¬p<N := fun h => hx (S.complete p hp h)
  simp [hn, Nat.not_le_of_lt hpU, hx, had p hp, (C.primes p hp).1.minFac_eq] at check

def lowOk (z : ℕ) (K : ℚ) (X : List ℕ) (N J : ℕ) : Bool :=
  decide (4 ≤ N ∧ 1 ≤ J ∧ K * score X * (B N ^ (opens X).length *
    ((((N : ℚ)+1)/(N-3))^J * ((z : ℚ)^J/(z^J-3)))) < 2)

theorem low {z N J : ℕ} {P : Finset ℕ} (C : Ctx P z) {K : ℚ} (hK : 0 ≤ K)
    (hlo : 2 ≤ K * ∏ p ∈ P, weight p) {X : List ℕ} (S : St P X N)
    (h : lowOk z K X N J = true) : False := by
  obtain ⟨hN,hJ,ht⟩ := of_decide_eq_true h
  rw [split_score S, ← mul_assoc] at hlo
  have hs : 0 ≤ score X := by
    apply List.prod_nonneg
    intro p hp
    obtain ⟨x,-,rfl⟩ := List.mem_map.mp hp
    unfold weight
    positivity
  exact (not_lt_of_ge (hlo.trans (mul_le_mul_of_nonneg_left (rem_bound C S hN hJ)
    (mul_nonneg hK hs)))) ht

def jumpOk (X : List ℕ) (U : ℕ) : Bool := decide (2 ≤ U ∧ 2 ≤ score X * weight (U-1))

theorem jump {P : Finset ℕ} {z N U : ℕ} (C : Ctx P z) (hi : ∏ p ∈ P, weight p < 2)
    {X : List ℕ} (S : St P X N) (h : jumpOk X U = true) : St P X U := by
  refine ⟨S.subset,S.nd,?_⟩
  intro p hp hpU
  by_contra hx
  obtain ⟨hU,hj⟩ := of_decide_eq_true h
  have hpos : (0 : ℚ) < p := by exact_mod_cast (C.primes p hp).1.pos
  have hle : (p : ℚ) ≤ (U-1 : ℕ) := by exact_mod_cast (by omega : p ≤ U-1)
  have hwp : weight (U-1) ≤ weight p := by
    unfold weight
    gcongr
  have hs : 0 ≤ score X := by
    apply List.prod_nonneg
    intro v hv
    obtain ⟨x,-,rfl⟩ := List.mem_map.mp hv
    unfold weight
    positivity
  have hsub : insert p X.toFinset ⊆ P :=
    Finset.insert_subset hp (fun q hq => S.subset q (List.mem_toFinset.mp hq))
  have hball : (∏ q ∈ insert p X.toFinset, weight q) ≤ ∏ q ∈ P, weight q :=
    Finset.prod_le_prod_of_subset_of_one_le hsub (fun i _ => by unfold weight; positivity)
      (fun i _ _ => by unfold weight; exact le_add_of_nonneg_right (by positivity))
  rw [Finset.prod_insert (fun h => hx (List.mem_toFinset.mp h)), List.prod_toFinset _ S.nd,mul_comm] at hball
  exact (not_lt_of_ge ((hj.trans (mul_le_mul_of_nonneg_left hwp hs)).trans hball)) hi

end OMA.UnitaryForest

/- Proof combinators for separately checking branches of a finite successor certificate. -/
namespace OMA.UnitaryForest

def Impossible (z : ℕ) (K : ℚ) (eligible : ℕ → Bool) (X : List ℕ) (N : ℕ) : Prop :=
  ∀ P : Finset ℕ, Ctx P z → 0 ≤ K → 2 ≤ K * ∏ p ∈ P, weight p →
    (∏ p ∈ P, weight p) < 2 → (∀ p ∈ P, eligible p = true) → St P X N → False

namespace Impossible
variable {z N U J : ℕ} {K : ℚ} {eligible : ℕ → Bool} {X : List ℕ}

theorem stop (J : ℕ) (h : lowOk z K X N J = true) : Impossible z K eligible X N :=
  fun _ C hK hlo _ _ S => low C hK hlo S h

theorem move (U : ℕ) (h : jumpOk X U = true) (t : Impossible z K eligible X U) :
    Impossible z K eligible X N := fun P C hK hlo hi had S => t P C hK hlo hi had (jump C hi S h)

theorem skip (U : ℕ) (h : winOk z eligible X N U = true) (t : Impossible z K eligible X U) :
    Impossible z K eligible X N := fun P C hK hlo hi had S => t P C hK hlo hi had (window C had S h)

theorem cases (h : N ∉ X) (yes : Impossible z K eligible (N::X) (N+1))
    (no : Impossible z K eligible X (N+1)) : Impossible z K eligible X N := by
  intro P C hK hlo hi had S
  by_cases hm : N∈P
  · apply yes P C hK hlo hi had
    refine ⟨fun p hp => ?_,List.nodup_cons.mpr ⟨h,S.nd⟩, fun q hq hN => ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hq
      · exact hm
      · exact S.subset _ hq
    · by_cases e : q=N
      · simp [e]
      · exact List.mem_cons_of_mem _ (S.complete _ hq (by omega))
  · apply no P C hK hlo hi had
    refine ⟨S.subset,S.nd,fun q hq hN => S.complete q hq ?_⟩
    have : q≠N := fun h => hm (h ▸ hq)
    omega

end Impossible
end OMA.UnitaryForest

/- The prime components of a unitary perfect number furnish a weighted successor forest. -/
namespace OMA.UnitaryForest

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts)

abbrev simple (n z : ℕ) := (n.primeFactors.erase 2).filter (fun p => ¬p∈({z} : Finset ℕ))

set_option maxRecDepth 4096 in
theorem prepare {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (hm : 24 ≤ padicValNat 2 n) :
    Ctx (simple n 257) 257 ∧
    2 ≤ (65537/65536 : ℚ) * ∏ p ∈ simple n 257, weight p ∧
    (∏ p ∈ simple n 257, weight p) < 2 := by
  have hz : Nat.Prime 257 := by norm_num
  have hn0 := hn.2.ne'
  have he : 2 ≤ n.factorization 257 := (hz.pow_dvd_iff_le_factorization hn0).mp ((hs 257).mpr rfl).2.2
  have hzpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hz,Nat.dvd_of_factorization_pos (by omega),hn0⟩
  have hs1 (p : ℕ) (hp : p∈n.primeFactors) (hp2 : p≠2) (hpz : p≠257) : n.factorization p=1 := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpos := hpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have h2 : ¬2≤n.factorization p := fun h => hpz ((hs p).mp
      ⟨hpr,hp2,(hpr.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  obtain ⟨hp,bal⟩ := kernel_balance_one hn hzpf (by decide) hs1
  have hK (c : ℕ) (hc : c.Prime) (hd : c ∣ 257^n.factorization 257) : c ∈ ({257} : Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨mem,_,un,_,_,sq,_,_⟩ := facts hp hK bal
  have C : Ctx (simple n 257) 257 := ⟨hz,by decide,hp,
    fun c hc h2 hz => mem c hc h2 (by simpa using hz),
    fun c hc h2 hz => un c hc h2 (by simpa using hz),
    fun c hc h2 hz => sq c hc h2 (by simpa using hz)⟩
  refine ⟨C,?_⟩
  let m := n.factorization 2
  let e := n.factorization 257
  have hm' : 24 ≤ m := by simpa [m,Nat.factorization_def n Nat.prime_two] using hm
  have small : 0 < (∏ p ∈ simple n 257, (p:ℚ)) :=
    Finset.prod_pos fun p h => by exact_mod_cast (C.primes p h).1.pos
  have weight_form : (∏ p ∈ simple n 257, weight p) =
      (∏ p ∈ simple n 257, ((p:ℚ)+1)) / (∏ p ∈ simple n 257, (p:ℚ)) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast (C.primes p hp).1.ne_zero
    unfold weight
    field_simp
  have hq := congrArg (Nat.cast : ℕ → ℚ) bal
  push_cast at hq
  change ((2:ℚ)^m+1)*(1+257^e)*(∏ p ∈ simple n 257, ((p:ℚ)+1)) =
    2^(m+1)*257^e*(∏ p ∈ simple n 257, (p:ℚ)) at hq
  have hbal : (1+1/(2:ℚ)^m)*(1+1/(257:ℚ)^e)*(∏ p ∈ simple n 257, weight p) = 2 := by
    rw [weight_form]
    field_simp
    rw [pow_succ] at hq
    linarith only [hq]
  have hpProd : 0 < ∏ p ∈ simple n 257, weight p := Finset.prod_pos fun _ _ => by unfold weight; positivity
  have s2 : 1 + 1 / (2:ℚ)^m ≤ 1 + 1 / 2^24 := by
    gcongr
    norm_num
  have sz : 1 + 1 / (257:ℚ)^e ≤ 1 + 1 / 257^2 := by
    gcongr
    norm_num
  have u : (1+1/(2:ℚ)^m)*(1+1/(257:ℚ)^e) ≤ 65537/65536 :=
    (mul_le_mul s2 sz (by positivity) (by positivity)).trans (by norm_num)
  have v : 1 < (1+1/(2:ℚ)^m)*(1+1/(257:ℚ)^e) := by
    have x : 0 < 1/(2:ℚ)^m := by positivity
    have y : 0 < 1/(257:ℚ)^e := by positivity
    nlinarith [mul_pos x y]
  exact ⟨hbal.symm.le.trans (mul_le_mul_of_nonneg_right u hpProd.le), by
    simpa only [one_mul,hbal] using (mul_lt_mul_of_pos_right v hpProd)⟩

end OMA.UnitaryForest

namespace OMA.UnitaryForest
theorem allowed {P : Finset ℕ} (C : Ctx P 257) (h5 : 5∈P) :
    ∀ p ∈ P, (decide (p≤5) || decide (p%3=1)) = true := by
  intro p hp
  by_cases h : p ≤ 5
  · simp [h]
  have h3 : ¬3 ∣ p := fun hd => by
    have := ((C.primes _ hp).1.dvd_iff_eq (by decide : 3 ≠ 1)).mp hd
    omega
  have no : ¬3 ∣ p+1 := fun hd => by
    have := C.unique 3 Nat.prime_three (by decide) (by decide) p hp 5 h5 hd (by decide)
    omega
  have hp3 : p%3=1 := by omega
  simp [hp3]

end OMA.UnitaryForest

namespace OMA.UnitaryForest.with13
private abbrev I := Impossible 257 (65537/65536) (fun p => p≤5 || p%3=1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s0 : I [131071, 16447, 16381, 8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 262143 := Impossible.stop 3 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s1 : I [131071, 16447, 16381, 8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 131072 := Impossible.skip 262143 (by decide +kernel) s0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s2 : I [16447, 16381, 8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 262143 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s3 : I [16447, 16381, 8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 131072 := Impossible.skip 262143 (by decide +kernel) s2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s4 : I [16447, 16381, 8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 131071 := Impossible.cases (by decide +kernel) s1 s3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s5 : I [16447, 16381, 8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 65789 := Impossible.skip 131071 (by decide +kernel) s4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s6 : I [16447, 16381, 8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 32895 := Impossible.skip 65789 (by decide +kernel) s5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s7 : I [16447, 16381, 8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32895 (by decide +kernel) s6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s8 : I [16381, 8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 131071 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s9 : I [16381, 8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 65789 := Impossible.skip 131071 (by decide +kernel) s8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s10 : I [16381, 8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 32895 := Impossible.skip 65789 (by decide +kernel) s9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s11 : I [16381, 8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32895 (by decide +kernel) s10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s12 : I [16381, 8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 16447 := Impossible.cases (by decide +kernel) s7 s11
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s13 : I [16381, 8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 16382 := Impossible.skip 16447 (by decide +kernel) s12
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s14 : I [16447, 8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 131071 := Impossible.stop 3 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s15 : I [16447, 8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 65789 := Impossible.skip 131071 (by decide +kernel) s14
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s16 : I [16447, 8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 32895 := Impossible.skip 65789 (by decide +kernel) s15
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s17 : I [16447, 8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32895 (by decide +kernel) s16
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s18 : I [8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 131071 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s19 : I [8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 65789 := Impossible.skip 131071 (by decide +kernel) s18
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s20 : I [8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 32895 := Impossible.skip 65789 (by decide +kernel) s19
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s21 : I [8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32895 (by decide +kernel) s20
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s22 : I [8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 16447 := Impossible.cases (by decide +kernel) s17 s21
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s23 : I [8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 16382 := Impossible.skip 16447 (by decide +kernel) s22
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s24 : I [8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 16381 := Impossible.cases (by decide +kernel) s13 s23
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s25 : I [8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 8222 := Impossible.skip 16381 (by decide +kernel) s24
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s26 : I [32887, 16447, 16381, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 131071 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s27 : I [32887, 16447, 16381, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 65775 := Impossible.skip 131071 (by decide +kernel) s26
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s28 : I [32887, 16447, 16381, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 32888 := Impossible.skip 65775 (by decide +kernel) s27
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s29 : I [16447, 16381, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 131071 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s30 : I [16447, 16381, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 65775 := Impossible.skip 131071 (by decide +kernel) s29
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s31 : I [16447, 16381, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 32888 := Impossible.skip 65775 (by decide +kernel) s30
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s32 : I [16447, 16381, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 32887 := Impossible.cases (by decide +kernel) s28 s31
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s33 : I [16447, 16381, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32887 (by decide +kernel) s32
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s34 : I [32887, 16381, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 131071 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s35 : I [32887, 16381, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 65775 := Impossible.skip 131071 (by decide +kernel) s34
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s36 : I [32887, 16381, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 32888 := Impossible.skip 65775 (by decide +kernel) s35
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s37 : I [16381, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 65775 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s38 : I [16381, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 32888 := Impossible.skip 65775 (by decide +kernel) s37
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s39 : I [16381, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 32887 := Impossible.cases (by decide +kernel) s36 s38
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s40 : I [16381, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32887 (by decide +kernel) s39
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s41 : I [16381, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 16447 := Impossible.cases (by decide +kernel) s33 s40
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s42 : I [16381, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 16382 := Impossible.skip 16447 (by decide +kernel) s41
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s43 : I [32887, 16447, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 131071 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s44 : I [32887, 16447, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 65775 := Impossible.skip 131071 (by decide +kernel) s43
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s45 : I [32887, 16447, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 32888 := Impossible.skip 65775 (by decide +kernel) s44
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s46 : I [16447, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 131071 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s47 : I [16447, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 65775 := Impossible.skip 131071 (by decide +kernel) s46
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s48 : I [16447, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 32888 := Impossible.skip 65775 (by decide +kernel) s47
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s49 : I [16447, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 32887 := Impossible.cases (by decide +kernel) s45 s48
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s50 : I [16447, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32887 (by decide +kernel) s49
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s51 : I [32887, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 65775 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s52 : I [32887, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 32888 := Impossible.skip 65775 (by decide +kernel) s51
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s53 : I [8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 65775 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s54 : I [8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 32888 := Impossible.skip 65775 (by decide +kernel) s53
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s55 : I [8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 32887 := Impossible.cases (by decide +kernel) s52 s54
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s56 : I [8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32887 (by decide +kernel) s55
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s57 : I [8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 16447 := Impossible.cases (by decide +kernel) s50 s56
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s58 : I [8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 16382 := Impossible.skip 16447 (by decide +kernel) s57
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s59 : I [8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 16381 := Impossible.cases (by decide +kernel) s42 s58
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s60 : I [8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 8222 := Impossible.skip 16381 (by decide +kernel) s59
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s61 : I [8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 8221 := Impossible.cases (by decide +kernel) s25 s60
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s62 : I [8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 8192 := Impossible.skip 8221 (by decide +kernel) s61
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s63 : I [16447, 8221, 4111, 1663, 631, 79, 3, 5, 7, 13] 65789 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s64 : I [16447, 8221, 4111, 1663, 631, 79, 3, 5, 7, 13] 32895 := Impossible.skip 65789 (by decide +kernel) s63
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s65 : I [16447, 8221, 4111, 1663, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32895 (by decide +kernel) s64
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s66 : I [8221, 4111, 1663, 631, 79, 3, 5, 7, 13] 65789 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s67 : I [8221, 4111, 1663, 631, 79, 3, 5, 7, 13] 32895 := Impossible.skip 65789 (by decide +kernel) s66
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s68 : I [8221, 4111, 1663, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32895 (by decide +kernel) s67
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s69 : I [8221, 4111, 1663, 631, 79, 3, 5, 7, 13] 16447 := Impossible.cases (by decide +kernel) s65 s68
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s70 : I [8221, 4111, 1663, 631, 79, 3, 5, 7, 13] 16443 := Impossible.skip 16447 (by decide +kernel) s69
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s71 : I [8221, 4111, 1663, 631, 79, 3, 5, 7, 13] 8222 := Impossible.skip 16443 (by decide +kernel) s70
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s72 : I [32887, 16447, 4111, 1663, 631, 79, 3, 5, 7, 13] 65775 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s73 : I [32887, 16447, 4111, 1663, 631, 79, 3, 5, 7, 13] 32888 := Impossible.skip 65775 (by decide +kernel) s72
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s74 : I [16447, 4111, 1663, 631, 79, 3, 5, 7, 13] 65775 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s75 : I [16447, 4111, 1663, 631, 79, 3, 5, 7, 13] 32888 := Impossible.skip 65775 (by decide +kernel) s74
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s76 : I [16447, 4111, 1663, 631, 79, 3, 5, 7, 13] 32887 := Impossible.cases (by decide +kernel) s73 s75
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s77 : I [16447, 4111, 1663, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32887 (by decide +kernel) s76
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s78 : I [4111, 1663, 631, 79, 3, 5, 7, 13] 32887 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s79 : I [4111, 1663, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32887 (by decide +kernel) s78
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s80 : I [4111, 1663, 631, 79, 3, 5, 7, 13] 16447 := Impossible.cases (by decide +kernel) s77 s79
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s81 : I [4111, 1663, 631, 79, 3, 5, 7, 13] 16443 := Impossible.skip 16447 (by decide +kernel) s80
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s82 : I [4111, 1663, 631, 79, 3, 5, 7, 13] 8222 := Impossible.skip 16443 (by decide +kernel) s81
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s83 : I [4111, 1663, 631, 79, 3, 5, 7, 13] 8221 := Impossible.cases (by decide +kernel) s71 s82
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s84 : I [4111, 1663, 631, 79, 3, 5, 7, 13] 8192 := Impossible.skip 8221 (by decide +kernel) s83
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s85 : I [4111, 1663, 631, 79, 3, 5, 7, 13] 8191 := Impossible.cases (by decide +kernel) s62 s84
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s86 : I [4111, 1663, 631, 79, 3, 5, 7, 13] 4112 := Impossible.skip 8191 (by decide +kernel) s85
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s87 : I [16447, 16381, 8191, 1663, 631, 79, 3, 5, 7, 13] 65789 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s88 : I [16447, 16381, 8191, 1663, 631, 79, 3, 5, 7, 13] 32895 := Impossible.skip 65789 (by decide +kernel) s87
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s89 : I [16447, 16381, 8191, 1663, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32895 (by decide +kernel) s88
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s90 : I [16381, 8191, 1663, 631, 79, 3, 5, 7, 13] 32895 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s91 : I [16381, 8191, 1663, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32895 (by decide +kernel) s90
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s92 : I [16381, 8191, 1663, 631, 79, 3, 5, 7, 13] 16447 := Impossible.cases (by decide +kernel) s89 s91
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s93 : I [16381, 8191, 1663, 631, 79, 3, 5, 7, 13] 16382 := Impossible.skip 16447 (by decide +kernel) s92
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s94 : I [16447, 8191, 1663, 631, 79, 3, 5, 7, 13] 32895 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s95 : I [16447, 8191, 1663, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32895 (by decide +kernel) s94
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s96 : I [8191, 1663, 631, 79, 3, 5, 7, 13] 32895 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s97 : I [8191, 1663, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32895 (by decide +kernel) s96
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s98 : I [8191, 1663, 631, 79, 3, 5, 7, 13] 16447 := Impossible.cases (by decide +kernel) s95 s97
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s99 : I [8191, 1663, 631, 79, 3, 5, 7, 13] 16382 := Impossible.skip 16447 (by decide +kernel) s98
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s100 : I [8191, 1663, 631, 79, 3, 5, 7, 13] 16381 := Impossible.cases (by decide +kernel) s93 s99
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s101 : I [8191, 1663, 631, 79, 3, 5, 7, 13] 8192 := Impossible.skip 16381 (by decide +kernel) s100
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s102 : I [16447, 1663, 631, 79, 3, 5, 7, 13] 32895 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s103 : I [16447, 1663, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32895 (by decide +kernel) s102
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s104 : I [1663, 631, 79, 3, 5, 7, 13] 32895 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s105 : I [1663, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32895 (by decide +kernel) s104
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s106 : I [1663, 631, 79, 3, 5, 7, 13] 16447 := Impossible.cases (by decide +kernel) s103 s105
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s107 : I [1663, 631, 79, 3, 5, 7, 13] 16383 := Impossible.skip 16447 (by decide +kernel) s106
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s108 : I [1663, 631, 79, 3, 5, 7, 13] 8192 := Impossible.skip 16383 (by decide +kernel) s107
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s109 : I [1663, 631, 79, 3, 5, 7, 13] 8191 := Impossible.cases (by decide +kernel) s101 s108
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s110 : I [1663, 631, 79, 3, 5, 7, 13] 4112 := Impossible.skip 8191 (by decide +kernel) s109
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s111 : I [1663, 631, 79, 3, 5, 7, 13] 4111 := Impossible.cases (by decide +kernel) s86 s110
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s112 : I [1663, 631, 79, 3, 5, 7, 13] 3327 := Impossible.skip 4111 (by decide +kernel) s111
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s113 : I [1663, 631, 79, 3, 5, 7, 13] 1664 := Impossible.skip 3327 (by decide +kernel) s112
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s114 : I [16447, 16381, 8221, 8191, 4111, 631, 79, 3, 5, 7, 13] 32895 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s115 : I [16447, 16381, 8221, 8191, 4111, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32895 (by decide +kernel) s114
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s116 : I [16381, 8221, 8191, 4111, 631, 79, 3, 5, 7, 13] 32895 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s117 : I [16381, 8221, 8191, 4111, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32895 (by decide +kernel) s116
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s118 : I [16381, 8221, 8191, 4111, 631, 79, 3, 5, 7, 13] 16447 := Impossible.cases (by decide +kernel) s115 s117
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s119 : I [16381, 8221, 8191, 4111, 631, 79, 3, 5, 7, 13] 16382 := Impossible.skip 16447 (by decide +kernel) s118
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s120 : I [16447, 8221, 8191, 4111, 631, 79, 3, 5, 7, 13] 32895 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s121 : I [16447, 8221, 8191, 4111, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32895 (by decide +kernel) s120
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s122 : I [8221, 8191, 4111, 631, 79, 3, 5, 7, 13] 32895 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s123 : I [8221, 8191, 4111, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32895 (by decide +kernel) s122
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s124 : I [8221, 8191, 4111, 631, 79, 3, 5, 7, 13] 16447 := Impossible.cases (by decide +kernel) s121 s123
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s125 : I [8221, 8191, 4111, 631, 79, 3, 5, 7, 13] 16382 := Impossible.skip 16447 (by decide +kernel) s124
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s126 : I [8221, 8191, 4111, 631, 79, 3, 5, 7, 13] 16381 := Impossible.cases (by decide +kernel) s119 s125
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s127 : I [8221, 8191, 4111, 631, 79, 3, 5, 7, 13] 8222 := Impossible.skip 16381 (by decide +kernel) s126
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s128 : I [16447, 16381, 8191, 4111, 631, 79, 3, 5, 7, 13] 32887 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s129 : I [16447, 16381, 8191, 4111, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32887 (by decide +kernel) s128
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s130 : I [16381, 8191, 4111, 631, 79, 3, 5, 7, 13] 32887 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s131 : I [16381, 8191, 4111, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32887 (by decide +kernel) s130
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s132 : I [16381, 8191, 4111, 631, 79, 3, 5, 7, 13] 16447 := Impossible.cases (by decide +kernel) s129 s131
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s133 : I [16381, 8191, 4111, 631, 79, 3, 5, 7, 13] 16382 := Impossible.skip 16447 (by decide +kernel) s132
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s134 : I [16447, 8191, 4111, 631, 79, 3, 5, 7, 13] 32887 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s135 : I [16447, 8191, 4111, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32887 (by decide +kernel) s134
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s136 : I [8191, 4111, 631, 79, 3, 5, 7, 13] 32887 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s137 : I [8191, 4111, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32887 (by decide +kernel) s136
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s138 : I [8191, 4111, 631, 79, 3, 5, 7, 13] 16447 := Impossible.cases (by decide +kernel) s135 s137
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s139 : I [8191, 4111, 631, 79, 3, 5, 7, 13] 16382 := Impossible.skip 16447 (by decide +kernel) s138
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s140 : I [8191, 4111, 631, 79, 3, 5, 7, 13] 16381 := Impossible.cases (by decide +kernel) s133 s139
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s141 : I [8191, 4111, 631, 79, 3, 5, 7, 13] 8222 := Impossible.skip 16381 (by decide +kernel) s140
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s142 : I [8191, 4111, 631, 79, 3, 5, 7, 13] 8221 := Impossible.cases (by decide +kernel) s127 s141
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s143 : I [8191, 4111, 631, 79, 3, 5, 7, 13] 8192 := Impossible.skip 8221 (by decide +kernel) s142
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s144 : I [8221, 4111, 631, 79, 3, 5, 7, 13] 16443 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s145 : I [8221, 4111, 631, 79, 3, 5, 7, 13] 8222 := Impossible.skip 16443 (by decide +kernel) s144
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s146 : I [4111, 631, 79, 3, 5, 7, 13] 16443 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s147 : I [4111, 631, 79, 3, 5, 7, 13] 8222 := Impossible.skip 16443 (by decide +kernel) s146
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s148 : I [4111, 631, 79, 3, 5, 7, 13] 8221 := Impossible.cases (by decide +kernel) s145 s147
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s149 : I [4111, 631, 79, 3, 5, 7, 13] 8192 := Impossible.skip 8221 (by decide +kernel) s148
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s150 : I [4111, 631, 79, 3, 5, 7, 13] 8191 := Impossible.cases (by decide +kernel) s143 s149
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s151 : I [4111, 631, 79, 3, 5, 7, 13] 4112 := Impossible.skip 8191 (by decide +kernel) s150
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s152 : I [8191, 631, 79, 3, 5, 7, 13] 16381 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s153 : I [8191, 631, 79, 3, 5, 7, 13] 8192 := Impossible.skip 16381 (by decide +kernel) s152
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s154 : I [631, 79, 3, 5, 7, 13] 16383 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s155 : I [631, 79, 3, 5, 7, 13] 8192 := Impossible.skip 16383 (by decide +kernel) s154
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s156 : I [631, 79, 3, 5, 7, 13] 8191 := Impossible.cases (by decide +kernel) s153 s155
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s157 : I [631, 79, 3, 5, 7, 13] 4112 := Impossible.skip 8191 (by decide +kernel) s156
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s158 : I [631, 79, 3, 5, 7, 13] 4111 := Impossible.cases (by decide +kernel) s151 s157
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s159 : I [631, 79, 3, 5, 7, 13] 3327 := Impossible.skip 4111 (by decide +kernel) s158
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s160 : I [631, 79, 3, 5, 7, 13] 1664 := Impossible.skip 3327 (by decide +kernel) s159
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s161 : I [631, 79, 3, 5, 7, 13] 1663 := Impossible.cases (by decide +kernel) s113 s160
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s162 : I [631, 79, 3, 5, 7, 13] 1489 := Impossible.skip 1663 (by decide +kernel) s161
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s163 : I [631, 79, 3, 5, 7, 13] 745 := Impossible.skip 1489 (by decide +kernel) s162
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s164 : I [631, 79, 3, 5, 7, 13] 632 := Impossible.move 745 (by decide +kernel) s163
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s165 : I [4111, 1663, 79, 3, 5, 7, 13] 8191 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s166 : I [4111, 1663, 79, 3, 5, 7, 13] 4112 := Impossible.skip 8191 (by decide +kernel) s165
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s167 : I [1663, 79, 3, 5, 7, 13] 8191 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s168 : I [1663, 79, 3, 5, 7, 13] 4112 := Impossible.skip 8191 (by decide +kernel) s167
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s169 : I [1663, 79, 3, 5, 7, 13] 4111 := Impossible.cases (by decide +kernel) s166 s168
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s170 : I [1663, 79, 3, 5, 7, 13] 3327 := Impossible.skip 4111 (by decide +kernel) s169
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s171 : I [1663, 79, 3, 5, 7, 13] 1664 := Impossible.skip 3327 (by decide +kernel) s170
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s172 : I [4111, 2053, 79, 3, 5, 7, 13] 8191 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s173 : I [4111, 2053, 79, 3, 5, 7, 13] 4112 := Impossible.skip 8191 (by decide +kernel) s172
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s174 : I [2053, 79, 3, 5, 7, 13] 8191 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s175 : I [2053, 79, 3, 5, 7, 13] 4112 := Impossible.skip 8191 (by decide +kernel) s174
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s176 : I [2053, 79, 3, 5, 7, 13] 4111 := Impossible.cases (by decide +kernel) s173 s175
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s177 : I [2053, 79, 3, 5, 7, 13] 4107 := Impossible.skip 4111 (by decide +kernel) s176
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s178 : I [2053, 79, 3, 5, 7, 13] 2054 := Impossible.skip 4107 (by decide +kernel) s177
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s179 : I [4111, 79, 3, 5, 7, 13] 8191 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s180 : I [4111, 79, 3, 5, 7, 13] 4112 := Impossible.skip 8191 (by decide +kernel) s179
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s181 : I [79, 3, 5, 7, 13] 8191 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s182 : I [79, 3, 5, 7, 13] 4112 := Impossible.skip 8191 (by decide +kernel) s181
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s183 : I [79, 3, 5, 7, 13] 4111 := Impossible.cases (by decide +kernel) s180 s182
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s184 : I [79, 3, 5, 7, 13] 4107 := Impossible.skip 4111 (by decide +kernel) s183
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s185 : I [79, 3, 5, 7, 13] 2054 := Impossible.skip 4107 (by decide +kernel) s184
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s186 : I [79, 3, 5, 7, 13] 2053 := Impossible.cases (by decide +kernel) s178 s185
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s187 : I [79, 3, 5, 7, 13] 1664 := Impossible.skip 2053 (by decide +kernel) s186
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s188 : I [79, 3, 5, 7, 13] 1663 := Impossible.cases (by decide +kernel) s171 s187
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s189 : I [79, 3, 5, 7, 13] 1263 := Impossible.skip 1663 (by decide +kernel) s188
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s190 : I [79, 3, 5, 7, 13] 632 := Impossible.skip 1263 (by decide +kernel) s189
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s191 : I [79, 3, 5, 7, 13] 631 := Impossible.cases (by decide +kernel) s164 s190
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s192 : I [79, 3, 5, 7, 13] 342 := Impossible.skip 631 (by decide +kernel) s191
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s193 : I [79, 3, 5, 7, 13] 80 := Impossible.move 342 (by decide +kernel) s192
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s194 : I [2557, 1279, 823, 103, 3, 5, 7, 13] 4111 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s195 : I [2557, 1279, 823, 103, 3, 5, 7, 13] 2558 := Impossible.skip 4111 (by decide +kernel) s194
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s196 : I [1279, 823, 103, 3, 5, 7, 13] 4111 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s197 : I [1279, 823, 103, 3, 5, 7, 13] 2558 := Impossible.skip 4111 (by decide +kernel) s196
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s198 : I [1279, 823, 103, 3, 5, 7, 13] 2557 := Impossible.cases (by decide +kernel) s195 s197
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s199 : I [1279, 823, 103, 3, 5, 7, 13] 1280 := Impossible.skip 2557 (by decide +kernel) s198
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s200 : I [823, 103, 3, 5, 7, 13] 4111 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s201 : I [823, 103, 3, 5, 7, 13] 2559 := Impossible.skip 4111 (by decide +kernel) s200
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s202 : I [823, 103, 3, 5, 7, 13] 1280 := Impossible.skip 2559 (by decide +kernel) s201
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s203 : I [823, 103, 3, 5, 7, 13] 1279 := Impossible.cases (by decide +kernel) s199 s202
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s204 : I [823, 103, 3, 5, 7, 13] 824 := Impossible.skip 1279 (by decide +kernel) s203
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s205 : I [1279, 103, 3, 5, 7, 13] 2557 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s206 : I [1279, 103, 3, 5, 7, 13] 1280 := Impossible.skip 2557 (by decide +kernel) s205
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s207 : I [103, 3, 5, 7, 13] 2559 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s208 : I [103, 3, 5, 7, 13] 1280 := Impossible.skip 2559 (by decide +kernel) s207
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s209 : I [103, 3, 5, 7, 13] 1279 := Impossible.cases (by decide +kernel) s206 s208
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s210 : I [103, 3, 5, 7, 13] 824 := Impossible.skip 1279 (by decide +kernel) s209
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s211 : I [103, 3, 5, 7, 13] 823 := Impossible.cases (by decide +kernel) s204 s210
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s212 : I [103, 3, 5, 7, 13] 681 := Impossible.skip 823 (by decide +kernel) s211
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s213 : I [103, 3, 5, 7, 13] 341 := Impossible.skip 681 (by decide +kernel) s212
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s214 : I [103, 3, 5, 7, 13] 171 := Impossible.skip 341 (by decide +kernel) s213
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s215 : I [103, 3, 5, 7, 13] 104 := Impossible.move 171 (by decide +kernel) s214
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s216 : I [1039, 127, 3, 5, 7, 13] 2079 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s217 : I [1039, 127, 3, 5, 7, 13] 1040 := Impossible.skip 2079 (by decide +kernel) s216
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s218 : I [1663, 1279, 127, 3, 5, 7, 13] 2557 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s219 : I [1663, 1279, 127, 3, 5, 7, 13] 1664 := Impossible.skip 2557 (by decide +kernel) s218
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s220 : I [1279, 127, 3, 5, 7, 13] 2557 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s221 : I [1279, 127, 3, 5, 7, 13] 1664 := Impossible.skip 2557 (by decide +kernel) s220
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s222 : I [1279, 127, 3, 5, 7, 13] 1663 := Impossible.cases (by decide +kernel) s219 s221
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s223 : I [1279, 127, 3, 5, 7, 13] 1280 := Impossible.skip 1663 (by decide +kernel) s222
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s224 : I [1663, 127, 3, 5, 7, 13] 2539 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s225 : I [1663, 127, 3, 5, 7, 13] 1664 := Impossible.skip 2539 (by decide +kernel) s224
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s226 : I [127, 3, 5, 7, 13] 2539 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s227 : I [127, 3, 5, 7, 13] 1664 := Impossible.skip 2539 (by decide +kernel) s226
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s228 : I [127, 3, 5, 7, 13] 1663 := Impossible.cases (by decide +kernel) s225 s227
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s229 : I [127, 3, 5, 7, 13] 1280 := Impossible.skip 1663 (by decide +kernel) s228
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s230 : I [127, 3, 5, 7, 13] 1279 := Impossible.cases (by decide +kernel) s223 s229
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s231 : I [127, 3, 5, 7, 13] 1040 := Impossible.skip 1279 (by decide +kernel) s230
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s232 : I [127, 3, 5, 7, 13] 1039 := Impossible.cases (by decide +kernel) s217 s231
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s233 : I [127, 3, 5, 7, 13] 521 := Impossible.skip 1039 (by decide +kernel) s232
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s234 : I [127, 3, 5, 7, 13] 261 := Impossible.skip 521 (by decide +kernel) s233
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s235 : I [127, 3, 5, 7, 13] 131 := Impossible.skip 261 (by decide +kernel) s234
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s236 : I [127, 3, 5, 7, 13] 128 := Impossible.move 131 (by decide +kernel) s235
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s237 : I [3, 5, 7, 13] 1017 := Impossible.stop 2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s238 : I [3, 5, 7, 13] 509 := Impossible.skip 1017 (by decide +kernel) s237
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s239 : I [3, 5, 7, 13] 255 := Impossible.skip 509 (by decide +kernel) s238
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s240 : I [3, 5, 7, 13] 128 := Impossible.skip 255 (by decide +kernel) s239
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s241 : I [3, 5, 7, 13] 127 := Impossible.cases (by decide +kernel) s236 s240
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s242 : I [3, 5, 7, 13] 104 := Impossible.skip 127 (by decide +kernel) s241
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s243 : I [3, 5, 7, 13] 103 := Impossible.cases (by decide +kernel) s215 s242
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s244 : I [3, 5, 7, 13] 80 := Impossible.skip 103 (by decide +kernel) s243
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s245 : I [3, 5, 7, 13] 79 := Impossible.cases (by decide +kernel) s193 s244
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s246 : I [3, 5, 7, 13] 65 := Impossible.skip 79 (by decide +kernel) s245
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem s247 : I [3, 5, 7, 13] 14 := Impossible.move 65 (by decide +kernel) s246
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem ruled : I [3, 5, 7, 13] 14 := s247
end OMA.UnitaryForest.with13

open OMA.UnitaryForest

set_option maxRecDepth 16384 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hs _ _ hm h3 h5 h7 h13 _ _
  exfalso
  let P := simple n 257
  have memP {p : ℕ} (hp : p.Prime) (hp2 : p≠2) (hz : p≠257) : p∈P ↔ p∣n := by
    simp only [P,simple,Finset.mem_filter,Finset.mem_erase,Finset.mem_singleton]
    exact ⟨fun h => Nat.dvd_of_mem_primeFactors h.1.2,fun h => ⟨⟨hp2,Nat.mem_primeFactors.mpr
      ⟨hp,h,hn.2.ne'⟩⟩,hz⟩⟩
  obtain ⟨C,lo,hi⟩ := prepare hn hs hm
  have h3p := (memP (by decide : Nat.Prime 3) (by decide) (by decide)).2 h3
  have h5p := (memP (by decide : Nat.Prime 5) (by decide) (by decide)).2 h5
  have h7p := (memP (by decide : Nat.Prime 7) (by decide) (by decide)).2 h7
  have had := allowed C h5p
  have small (p : ℕ) (hp : p∈P) (hlt : p<32) : p ∈ [3,5,7,13,19,31] := by
    have htab : ∀ p : Fin 32, (p:ℕ).Prime → p.val≠2 →
        (decide (p.val≤5) || decide (p.val%3=1))=true → p.val∈[3,5,7,13,19,31] := by decide +kernel
    exact htab ⟨p,hlt⟩ (C.primes _ hp).1 (C.primes _ hp).2 (had p hp)
  have h := (memP (by decide : Nat.Prime 13) (by decide) (by decide)).2 h13
  apply with13.ruled P C (by norm_num) lo hi had
  refine ⟨by simpa only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] using
    (show 3∈P ∧ 5∈P ∧ 7∈P ∧ 13∈P from ⟨h3p,h5p,h7p,h⟩),by decide,?_⟩
  intro p hp hlt
  have hc := small p hp (by omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc ⊢
  omega

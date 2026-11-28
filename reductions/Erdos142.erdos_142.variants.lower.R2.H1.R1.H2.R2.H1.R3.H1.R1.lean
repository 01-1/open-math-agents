import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3

/-!
At a first crossing write x = n / r₃(n). Separate the quantitative
three-term density input from a purely multicolor Ramsey problem.
Suppose a coloring avoiding four-term progressions with q colors can
be converted to a three-term-progression-free cover with t colors,
where t^σ ≤ D q and σ > 1/2. The covering inequality gives x ≤ t.
Translates of a four-term extremizer supply the starting coloring of
cost q r₄(n) ≤ 3 n (1 + log n). Quantitative Roth bounds absorb the
covering loss into x^η for any η > 0, preserving an exponent above 1/2.

The finite translate-cover argument below is taken from Pixelstorm44,
Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2, commit 6a62abd9.
The new Ramsey comparison is an open hypothesis.
-/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1

open Erdos142 Real

/-- A standard quantitative Roth consequence, weaker than stretched exponential
decay. It suffices at every fixed positive exponent, however small. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 2 ≤ n →
    (1 + log (n : ℝ)) * ((r 3 n : ℝ) / n) ^ η ≤ K

/-- Subquadratic comparison of multicolor van der Waerden numbers in coloring
form. The three-term cover can be recolored by choosing one set per point. -/
def H2 : Prop :=
  ∃ σ D : ℝ, 1 / 2 < σ ∧ 0 < D ∧ ∀ n q : ℕ, 2 ≤ n → ∀ f : ℕ → ℕ,
    (∀ x ∈ Finset.Icc 1 n, f x < q) →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4,
      a+i*d ∈ Finset.Icc 1 n ∧ f (a+i*d) = f a) →
    ∃ t : ℕ, ∃ B : Fin t → Finset ℕ,
      Finset.Icc 1 n ⊆ Finset.univ.biUnion B ∧
      (∀ i, B i ⊆ Finset.Icc 1 n ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
      (t : ℝ) ^ σ ≤ D * q

theorem popularShift : ∀ N : ℕ, 2 ≤ N → ∀ A U : Finset ℕ, A ⊆ Finset.Icc 1 N → U ⊆ Finset.Icc 1 N →
    ∃ s t : ℕ, ∃ V ⊆ U, (V.card : ℝ) ≤ (1 - (A.card : ℝ)/(2*N)) * U.card ∧
      ∀ x ∈ U, x ∉ V → ∃ y ∈ A, x+s = y+t := by
  classical
  intro N hN A U hA hU
  let P := U ×ˢ A
  let D := Finset.range (2*N)
  let diff (z : ℕ × ℕ) := z.1 + N - z.2
  let fiber (j : ℕ) := P.filter fun z => diff z = j
  have hxy {z : ℕ × ℕ} (hz : z ∈ P) :
      (1 ≤ z.1 ∧ z.1 ≤ N) ∧ 1 ≤ z.2 ∧ z.2 ≤ N :=
    ⟨Finset.mem_Icc.mp (hU (Finset.mem_product.mp hz).1),
     Finset.mem_Icc.mp (hA (Finset.mem_product.mp hz).2)⟩
  have hmap : (P : Set (ℕ × ℕ)).MapsTo diff D := by
    intro z hz
    have hh := hxy hz
    apply Finset.mem_range.mpr
    dsimp [diff]
    omega
  obtain ⟨j,hj,hmax⟩ := D.exists_max_image (fun i => (fiber i).card)
    (show D.Nonempty from ⟨0, Finset.mem_range.mpr (by omega)⟩)
  have hmass : U.card*A.card ≤ (2*N)*(fiber j).card := by
    calc
      U.card*A.card = P.card := (Finset.card_product U A).symm
      _ = ∑ i ∈ D, (fiber i).card := Finset.card_eq_sum_card_fiberwise hmap
      _ ≤ ∑ _i ∈ D, (fiber j).card := Finset.sum_le_sum hmax
      _ = _ := by simp [D]
  let E := (fiber j).image Prod.fst
  have heq {z : ℕ × ℕ} (hz : z ∈ fiber j) : z.1+N = z.2+j := by
    obtain ⟨hzP,hj'⟩ := Finset.mem_filter.mp hz
    have hh := hxy hzP
    change z.1+N-z.2 = j at hj'
    omega
  have hcard : E.card = (fiber j).card := by
    apply Finset.card_image_of_injOn
    intro z hz w hw h
    apply Prod.ext h
    have h1 := heq hz
    have h2 := heq hw
    change z.1 = w.1 at h
    omega
  have hEU : E ⊆ U := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
  refine ⟨N,j,U \ E,Finset.sdiff_subset,?_,?_⟩
  · have hNpos : 0 < (2*(N:ℝ)) := by exact_mod_cast (show 0 < 2*N by omega)
    have hm : (U.card:ℝ)*A.card ≤ (2*(N:ℝ))*E.card := by rw [hcard]; exact_mod_cast hmass
    have hfrac : (A.card:ℝ)/(2*N)*U.card ≤ E.card := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hNpos]
      nlinarith only [hm]
    rw [Finset.card_sdiff_of_subset hEU, Nat.cast_sub (Finset.card_mono hEU)]
    linarith
  · intro x hx hn
    have hxE : x ∈ E := by by_contra h; exact hn (Finset.mem_sdiff.mpr ⟨hx,h⟩)
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hxE
    exact ⟨z.2,(Finset.mem_product.mp (Finset.mem_filter.mp hz).1).2,heq hz⟩

/-- After m shifts, the uncovered portion decreases exponentially. -/
private theorem iterateCover {N : ℕ} (hN : 2 ≤ N)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) (m : ℕ) :
    ∃ U ⊆ Finset.Icc 1 N, ∃ s t : ℕ → ℕ,
      (U.card : ℝ) ≤ N * exp (-((A.card : ℝ)/(2*N)) * m) ∧
      ∀ x ∈ Finset.Icc 1 N, x ∉ U → ∃ i < m, ∃ y ∈ A, x+s i = y+t i := by
  let p : ℝ := (A.card : ℝ)/(2*N)
  change ∃ U ⊆ Finset.Icc 1 N, ∃ s t : ℕ → ℕ, (U.card : ℝ) ≤ N * exp (-p * m) ∧ _
  induction m with
  | zero =>
    refine ⟨_, Finset.Subset.rfl, fun _ => 0, fun _ => 0, ?_, ?_⟩
    · simp [Nat.card_Icc]
    · intro x hx hn
      exact (hn hx).elim
  | succ m ih =>
    obtain ⟨U, hU, s, t, hcount, hcovered⟩ := ih
    obtain ⟨u, v, V, hVU, hV, hnew⟩ := popularShift N hN A U hA hU
    refine ⟨V, hVU.trans hU, Function.update s m u, Function.update t m v, ?_, ?_⟩
    · calc
        (V.card : ℝ) ≤ (1-p) * U.card := hV
        _ ≤ exp (-p) * U.card := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith [Real.add_one_le_exp (-p)]
        _ ≤ exp (-p) * (N * exp (-p * m)) :=
          mul_le_mul_of_nonneg_left hcount (exp_pos _).le
        _ = N * exp (-p * (m+1 : ℕ)) := by
          rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, exp_add]
          ring
    · intro x hx hxV
      by_cases hxU : x ∈ U
      · obtain ⟨y, hy, hxy⟩ := hnew x hxU hxV
        exact ⟨m, by omega, y, hy, by simpa using hxy⟩
      · obtain ⟨i, hi, y, hy, hxy⟩ := hcovered x hx hxU
        exact ⟨i, by omega, y, hy, by simpa [Function.update_of_ne (Nat.ne_of_lt hi)] using hxy⟩

/-- An extremal set supplies a cover of cost at most 3N(1+log N)/|A|. -/
private theorem cover {N : ℕ} (hN : 2 ≤ N) {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (ha : 0 < A.card) :
    ∃ q : ℕ, ∃ s t : ℕ → ℕ,
      (q : ℝ)*A.card ≤ 3*N*(1+log N) ∧
      ∀ x ∈ Finset.Icc 1 N, ∃ i < q, ∃ y ∈ A, x+s i = y+t i := by
  have hNr : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hAr : (0:ℝ) < A.card := by exact_mod_cast ha
  have hAN : (A.card : ℝ) ≤ N := by exact_mod_cast (Finset.card_mono hA).trans_eq (Nat.card_Icc 1 N)
  have hlog : 0 ≤ log (N:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  let p : ℝ := A.card/(2*(N:ℝ))
  have hp : 0 < p := by dsimp [p]; positivity
  let z : ℝ := (1+log N)/p
  let q := ⌈z⌉₊
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hlo : 1+log N ≤ (q:ℝ)*p := (div_le_iff₀ hp).mp (Nat.le_ceil z)
  have hhi : (q:ℝ) < z+1 := Nat.ceil_lt_add_one hz
  obtain ⟨U, _, s, t, hcnt, hc⟩ := iterateCover hN hA q
  have hlt : (U.card : ℝ) < 1 := by
    calc
      (U.card : ℝ) ≤ N * exp (-p*q) := hcnt
      _ < N * exp (-log N) := by
        apply mul_lt_mul_of_pos_left _ hNr
        apply exp_lt_exp.mpr
        linarith [mul_comm (q:ℝ) p]
      _ = 1 := by rw [exp_neg, exp_log hNr]; exact mul_inv_cancel₀ hNr.ne'
  have hzero : U.card = 0 := by
    have : U.card < 1 := by exact_mod_cast hlt
    omega
  refine ⟨q, s, t, ?_, fun x hx => hc x hx (by simp [Finset.card_eq_zero.mp hzero])⟩
  have heq : z*(A.card:ℝ) = (1+log N)*(2*N) := by dsimp [z,p]; field_simp
  have h := mul_le_mul_of_nonneg_right hhi.le hAr.le
  rw [add_mul, heq, one_mul] at h
  nlinarith [mul_nonneg hNr.le hlog]

lemma no_positive_step {A : Set ℕ} {k : ℕ} (hk : 1 < k) (hfree : A.IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  rintro ⟨a, d, hd, hmem⟩
  let T := (Finset.range k).image fun i => a + i * d
  have hcard : T.card = k := by
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro x y h
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
    simp [T, Finset.card_image_of_injective _ hinj]
  have hsub : (T : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i (Finset.mem_range.mp hi)
  have hap' : (T : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, by simp [hcard], ?_⟩
    ext x
    simp [T]
  have hle := hfree (T : Set ℕ) hsub hap'
  exact (not_le_of_gt hk) (by exact_mod_cast hle)

/-- The natural-number supremum defining the extremal cardinality is attained. -/
lemma extremizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = r k N := by
  let c : Set ℕ := {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
    (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hnon : c.Nonempty := by
    refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro t ht hprogression
    have ht' : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    have hpos : 0 < (k : ℕ∞) := by exact_mod_cast (show 0 < k by omega)
    exact (Set.not_isAPOfLength_empty hpos (ht' ▸ hprogression)).elim
  have hbound : BddAbove c := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hs, _, rfl⟩
    exact (Finset.card_mono hs).trans_eq (Nat.card_Icc 1 N)
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem hnon hbound
  exact ⟨S, hS, hfree, hcard⟩



private theorem card_le_extremal {k n : ℕ} {B : Finset ℕ}
    (hB : B ⊆ Finset.Icc 1 n) (hf : (B : Set ℕ).IsAPOfLengthFree k) : B.card ≤ r k n := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨B, hB, hf, rfl⟩
  refine ⟨n, ?_⟩
  rintro j ⟨T, hT, -, rfl⟩
  exact (Finset.card_mono hT).trans_eq (Nat.card_Icc 1 n)

private theorem colored_extremizer {N : ℕ} (hN : 2 ≤ N) {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hfree : (A : Set ℕ).IsAPOfLengthFree 4) (hpos : 0 < A.card) :
    ∃ (q : ℕ) (f : ℕ → ℕ), (q : ℝ)*A.card ≤ 3*N*(1+log N) ∧
      (∀ x ∈ Finset.Icc 1 N, f x < q) ∧
      ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a+i*d ∈ Finset.Icc 1 N ∧ f (a+i*d) = f a := by
  classical
  obtain ⟨q,s,t,hcost,hcover⟩ := cover hN hA hpos
  let f (x : ℕ) := if hx : x ∈ Finset.Icc 1 N then (hcover x hx).choose else 0
  have hcol x (hx : x ∈ Finset.Icc 1 N) :
      f x < q ∧ ∃ y ∈ A, x+s (f x) = y+t (f x) := by
    simpa only [f, dif_pos hx] using (hcover x hx).choose_spec
  have hproper : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4,
      a+i*d ∈ Finset.Icc 1 N ∧ f (a+i*d) = f a := by
    rintro ⟨a,d,hd,hm⟩
    have haI : a ∈ Finset.Icc 1 N := by simpa using (hm 0 (by omega)).1
    obtain ⟨b,_,hb⟩ := (hcol a haI).2
    apply no_positive_step (by omega : 1 < 4) hfree
    refine ⟨b,d,hd,?_⟩
    intro i hi
    obtain ⟨y,hy,hyEq⟩ := (hcol _ (hm i hi).1).2
    rw [(hm i hi).2] at hyEq
    have : b+i*d = y := by omega
    simpa [this] using hy

  exact ⟨q,f,hcost,fun x hx => (hcol x hx).1,hproper⟩

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3.H1 := by
  classical
  intro roth ramsey
  obtain ⟨σ,D,hσ,hD,convertColors⟩ := ramsey
  let η := (σ - 1/2)/2
  have hη : 0 < η := by dsimp [η]; linarith
  have hgap : 1/2 < σ-η := by dsimp [η]; linarith
  obtain ⟨K,hK,hlog⟩ := roth η hη
  refine ⟨σ-η, 3*D*K+1, hgap, by positivity, ?_⟩
  intro m n hn hit _
  obtain ⟨A,hA,hfree,hsize⟩ := extremizer (by decide : 1 < 4) n
  rw [← hsize]
  have hpow : 0 < (2:ℝ)^m := by positivity
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h3 : 0 < r 3 n := by
    by_contra! h
    have : r 3 n = 0 := by omega
    rw [this, mul_zero] at hit
    omega
  have hprod : (2:ℝ)^m * r 3 n = n := by exact_mod_cast hit
  have hunit : (r 3 n : ℝ)/n = 1/(2:ℝ)^m := by
    rw [div_eq_div_iff hn'.ne' hpow.ne']; linarith [mul_comm ((2:ℝ)^m) (r 3 n : ℝ)]
  by_cases hN : 2 ≤ n
  · by_cases ha : A.card = 0
    · rw [ha, Nat.cast_zero]; positivity
    obtain ⟨q,f,hcost,hq,hproper⟩ := colored_extremizer hN hA hfree (Nat.pos_of_ne_zero ha)
    obtain ⟨t,B,hcover,hB,hcompare⟩ := convertColors n q hN f hq hproper
    have htotal : n ≤ t * r 3 n := calc
      n = (Finset.Icc 1 n).card := (Nat.card_Icc 1 n).symm
      _ ≤ (Finset.univ.biUnion B).card := Finset.card_mono hcover
      _ ≤ ∑ i, (B i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin t, r 3 n := Finset.sum_le_sum fun i _ => card_le_extremal (hB i).1 (hB i).2
      _ = _ := by simp
    have scaled : 2^m * r 3 n ≤ t * r 3 n := hit.trans_le htotal
    have hxt : (2:ℝ)^m ≤ t := by exact_mod_cast (Nat.le_of_mul_le_mul_right scaled h3)
    have hpower := (Real.rpow_le_rpow hpow.le hxt (by linarith : 0 ≤ σ)).trans hcompare
    have hl := hlog n hN
    rw [hunit, one_div, Real.inv_rpow hpow.le, ← div_eq_mul_inv] at hl
    have hxη : 0 < ((2:ℝ)^m)^η := Real.rpow_pos_of_pos hpow _
    have hxσ : 0 < ((2:ℝ)^m)^σ := Real.rpow_pos_of_pos hpow _
    have hb : ((2:ℝ)^m)^σ * A.card ≤ (3*D*K*n) * ((2:ℝ)^m)^η := calc
      _ ≤ (D*q)*A.card := mul_le_mul_of_nonneg_right hpower (Nat.cast_nonneg _)
      _ = D*((q:ℝ)*A.card) := by ring
      _ ≤ D*(3*n*(1+log n)) := mul_le_mul_of_nonneg_left hcost hD.le
      _ ≤ D*(3*n*(K*((2:ℝ)^m)^η)) := by gcongr; exact (div_le_iff₀ hxη).mp hl
      _ = _ := by ring
    have bound : (A.card:ℝ) ≤ (3*D*K*n) * ((1:ℝ)/2^m)^(σ-η) := by
      rw [one_div, Real.inv_rpow hpow.le, Real.rpow_sub hpow, inv_div]
      rw [← mul_div_assoc, le_div_iff₀ hxσ, mul_comm (A.card:ℝ)]
      exact hb
    calc
      (A.card:ℝ) ≤ _ := bound
      _ ≤ _ := by gcongr; linarith
  · have hn1 : n=1 := by omega
    subst n
    have hm0 : m=0 := by
      by_contra! h
      have htwo : 2 ≤ 2^m := by cases m <;> simp_all [pow_succ]
      nlinarith
    subst m
    have hs := (Finset.card_mono hA).trans_eq (Nat.card_Icc 1 1)
    have hs' : (A.card:ℝ) ≤ 1 := by exact_mod_cast hs
    simp only [pow_zero, div_one, Real.one_rpow, Nat.cast_one, mul_one]
    nlinarith [mul_pos hD hK]

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1

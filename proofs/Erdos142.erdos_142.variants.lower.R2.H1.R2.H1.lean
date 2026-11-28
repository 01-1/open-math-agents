import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2
import Mathlib

/-! Divergent reciprocal mass supplies arbitrarily large blocks covered by
translates of a block slice. The block reduction is by @stochastic-parrot-ftw
(PR #36944). The slice argument follows PR #41340 and the direct finite
union bound follows PR #37622, building on @Salofe and @weizj99. -/

namespace Erdos142BlockCover

open Finset

lemma shift_tuple_bound {N q s : ℕ} (hN : 0 < N) (hs : s ≤ N)
    (h : 2 * (N : ℝ) * Real.log N < q * (s : ℝ)) : N * (2 * N - s) ^ q < (2 * N) ^ q := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hm : 0 < 2 * (N : ℝ) := by positivity
  let p : ℝ := (s : ℝ) / (2 * N)
  have hp : p ≤ 1 := (div_le_one hm).2 (by
    have : (s : ℝ) ≤ N := by exact_mod_cast hs
    linarith)
  have hlog : Real.log N < q * p := by
    dsimp [p]
    rw [mul_div_assoc', lt_div_iff₀ hm]
    linarith
  have hpow : (1 - p) ^ q ≤ Real.exp (-(q * p)) := by
    rw [show -(q * p) = q * (-p) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) q
  have hsmall : (N : ℝ) * (1 - p) ^ q < 1 := by
    calc
      _ ≤ (N : ℝ) * Real.exp (-(q * p)) := mul_le_mul_of_nonneg_left hpow hNr.le
      _ = Real.exp (Real.log N - q * p) := by rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hNr]
      _ < Real.exp 0 := Real.exp_lt_exp.mpr (sub_neg.mpr hlog)
      _ = 1 := Real.exp_zero
  have hratio : ((2 * N - s : ℕ) : ℝ) / (2 * N) = 1 - p := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, sub_div, div_self hm.ne']
  have hfrac : (N : ℝ) * ((2 * N - s : ℕ) : ℝ) ^ q / (2 * N) ^ q < 1 := by
    rwa [mul_div_assoc, ← div_pow, hratio]
  have hreal := (div_lt_iff₀ (pow_pos hm q)).mp hfrac
  rw [one_mul] at hreal
  exact_mod_cast hreal

lemma finite_cover : ∀ (N q : ℕ) (S : Finset ℕ), 0 < N → 0 < q → S ⊆ Icc 1 N →
    2 * (N : ℝ) * Real.log N < q * (S.card : ℝ) →
    ∃ shifts : Fin q → ℕ, ∀ x ∈ Icc 1 N, ∃ t : Fin q, ∃ b ∈ S, x + N = shifts t + b := by
  intro N q S hN _ hS h
  have hsN : S.card ≤ N := by simpa using card_le_card hS
  let good (x : ℕ) := (univ : Finset (Fin (2 * N))).filter
    (fun (r : Fin (2 * N)) => ∃ b ∈ S, x + N = r.val + b)
  have goodCard (x : ℕ) (hx : x ∈ Icc 1 N) : S.card ≤ (good x).card := by
    have hx' := mem_Icc.mp hx
    let encode (b : S) : Fin (2 * N) :=
      ⟨x + N - b.val, by have := mem_Icc.mp (hS b.prop); omega⟩
    have hinj : Function.Injective encode := by
      intro b b' heq
      apply Subtype.ext
      have := mem_Icc.mp (hS b.prop)
      have := mem_Icc.mp (hS b'.prop)
      have he := congrArg Fin.val heq
      change x + N - b.val = x + N - b'.val at he
      omega
    have hsub : S.attach.image encode ⊆ good x := by
      rintro r hr
      obtain ⟨b, _, rfl⟩ := mem_image.mp hr
      apply mem_filter.mpr
      refine ⟨mem_univ _, b.val, b.prop, ?_⟩
      have := mem_Icc.mp (hS b.prop)
      change x + N = x + N - b.val + b.val
      omega
    rw [← card_attach, ← card_image_of_injective _ hinj]
    exact card_le_card hsub
  let bad x : Finset (Fin q → Fin (2 * N)) := Fintype.piFinset (fun _ => (good x)ᶜ)
  have hbad : ((Icc 1 N).biUnion bad).card < Fintype.card (Fin q → Fin (2 * N)) := by
    calc
      _ ≤ ∑ x ∈ Icc 1 N, (bad x).card := card_biUnion_le
      _ ≤ ∑ _x ∈ Icc 1 N, (2 * N - S.card) ^ q := by
        apply sum_le_sum
        intro x hx
        dsimp [bad]
        rw [Fintype.card_piFinset_const, card_compl, Fintype.card_fin]
        exact Nat.pow_le_pow_left (Nat.sub_le_sub_left (goodCard x hx) _) q
      _ = N * (2 * N - S.card) ^ q := by simp
      _ < _ := by simpa using shift_tuple_bound hN hsN h
  rw [← card_univ] at hbad
  obtain ⟨f, _, hf⟩ := exists_mem_notMem_of_card_lt_card hbad
  refine ⟨fun t => f t, fun x hx => ?_⟩
  have hmiss : f ∉ bad x := fun hmem => hf (mem_biUnion.mpr ⟨x, hx, hmem⟩)
  rw [Fintype.mem_piFinset] at hmiss
  push Not at hmiss
  obtain ⟨t, ht⟩ := hmiss
  have hgood : f t ∈ good x := by simpa [mem_compl] using ht
  obtain ⟨b, hb, heq⟩ := (mem_filter.mp hgood).2
  exact ⟨t, b, hb, heq⟩

open Filter Real

noncomputable def slice (A : Set ℕ) (j : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 (4 ^ j)).filter (fun b => 4 * 4 ^ j + b ∈ A)

lemma slice_mem {A : Set ℕ} {j b : ℕ} : b ∈ slice A j ↔ b ∈ Icc 1 (4 ^ j) ∧ 4 * 4 ^ j + b ∈ A := by
  simp only [slice, mem_filter]

set_option maxHeartbeats 600000 in
lemma reciprocals_of_slices (A : Set ℕ)
    (hA : ∀ x ∈ A, ∃ j : ℕ, 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j)
    (hs : Summable (fun j : ℕ => ((slice A j).card : ℝ) / 4 ^ j)) :
    Summable (A.indicator (fun n : ℕ => (n : ℝ)⁻¹)) := by
  classical
  choose j hjmin hjmax using fun x : A => hA x x.property
  let encode (x : A) : Σ i : ℕ, ↥(slice A i) :=
    ⟨j x, ⟨x.val - 4 * 4 ^ j x, slice_mem.mpr ⟨mem_Icc.mpr ⟨by have := hjmin x; omega,
      by have := hjmax x; omega⟩, by
        rw [Nat.add_sub_of_le (show 4 * 4 ^ j x ≤ x.val by have := hjmin x; omega)]
        exact x.property⟩⟩⟩
  have decode (x : A) : 4 * 4 ^ (encode x).1 + (encode x).2.val = x.val := by
    dsimp [encode]
    have := hjmin x
    omega
  have hinj : Function.Injective encode := by
    intro x y he
    apply Subtype.ext
    rw [← decode x, he, decode y]
  let mass : (Σ i : ℕ, ↥(slice A i)) → ℝ := fun ij => ((4 : ℝ) ^ ij.1)⁻¹
  have hmass : Summable mass := by
    refine (summable_sigma_of_nonneg (fun ij => by dsimp [mass]; positivity)).2 ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simpa only [mass, tsum_fintype, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, div_eq_mul_inv] using hs
  apply summable_subtype_iff_indicator.mp
  refine Summable.of_nonneg_of_le (f := mass ∘ encode) (g := fun x : A => (x.val : ℝ)⁻¹)
    (fun x => inv_nonneg.mpr (Nat.cast_nonneg _)) (fun x => ?_) (hmass.comp_injective hinj)
  change (x.val : ℝ)⁻¹ ≤ ((4 : ℝ) ^ j x)⁻¹
  apply inv_anti₀ (by positivity)
  exact_mod_cast (show 4 ^ j x ≤ x.val by have := hjmin x; omega)

/-! The block reduction and its palette size come from stochastic-parrot-ftw’s
PR 36944. This proof groups reciprocal mass by an injection into the block slices. -/

end Erdos142BlockCover

open Erdos142BlockCover Finset Filter Real in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2.H1 := by
  intro A hA hdiv J
  classical
  let palette (j : ℕ) := (⌈log ((4 ^ j : ℕ) : ℝ)⌉₊ + 1) ^ 4
  by_contra hfail
  have sparse (j : ℕ) (hj : J ≤ j) :
      (palette j : ℝ) * (slice A j).card ≤ 2 * ((4 ^ j : ℕ) : ℝ) * log ((4 ^ j : ℕ) : ℝ) := by
    by_contra! rich
    apply hfail
    obtain ⟨sh, hsh⟩ := finite_cover (4 ^ j) (palette j) (slice A j) (by positivity) (by dsimp [palette]; positivity)
      (fun b hb => (slice_mem.mp hb).1) rich
    refine ⟨j, hj, sh, fun x hx => ?_⟩
    obtain ⟨t, b, hb, eq⟩ := hsh x hx
    obtain ⟨hb₁, hb₂⟩ := slice_mem.mp hb
    exact ⟨t, b, hb₁, hb₂, eq⟩
  apply hdiv (reciprocals_of_slices A hA ?_)
  refine Summable.of_norm_bounded_eventually_nat
    ((Real.summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ))).mul_left 2) ?_
  filter_upwards [eventually_ge_atTop (max J 1)] with j hj
  let L := log ((4 ^ j : ℕ) : ℝ)
  have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast (le_of_max_le_right hj)
  have log_four : 1 ≤ log 4 :=
    ((lt_log_iff_exp_lt (by norm_num)).mpr (exp_one_lt_d9.trans (by norm_num))).le
  have hLj : (j : ℝ) ≤ L := by
    dsimp [L]
    rw [Nat.cast_pow, Nat.cast_ofNat, log_pow]
    exact le_mul_of_one_le_right (by positivity) log_four
  have hL₁ : (1 : ℝ) ≤ L := hj₁.trans hLj
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le zero_lt_one hL₁
  have hq : L ^ 4 ≤ (palette j : ℝ) := by
    change L ^ 4 ≤ (((⌈L⌉₊ + 1) ^ 4 : ℕ) : ℝ)
    push_cast
    exact pow_le_pow_left₀ hLpos.le ((Nat.le_ceil L).trans (by linarith)) _
  have hq' : (j : ℝ) ^ 2 * L ≤ (palette j : ℝ) := by
    calc
      _ ≤ L ^ 2 * L := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hLj _) hLpos.le
      _ = L ^ 3 := by ring
      _ ≤ L ^ 4 := by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hL₁
      _ ≤ _ := hq
  have hsparse := (mul_le_mul_of_nonneg_right hq' (show (0 : ℝ) ≤ (slice A j).card by positivity)).trans
    (sparse j (le_of_max_le_left hj))
  have hd : ((slice A j).card : ℝ) * (j : ℝ) ^ 2 ≤ 2 * (4 : ℝ) ^ j := by
    apply le_of_mul_le_mul_left _ hLpos
    dsimp [L] at hsparse ⊢
    push_cast at hsparse ⊢
    nlinarith only [hsparse]
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact hd

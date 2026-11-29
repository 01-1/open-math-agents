import OMAStatements.S_oeis_a320926
import Mathlib

namespace OMA.S_oeis_a320926.Proof

private noncomputable def α : ℝ := 1 - 1 / Real.sqrt 2
private noncomputable def ρ : ℝ := 3 / 2 - Real.sqrt 2
private noncomputable def δ : ℝ := Real.sqrt 2 - 1

private lemma sqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private lemma sqrt2_bounds : (1.41 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < (1.42 : ℝ) := by
  have h0 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsq : Real.sqrt 2 ^ 2 = 2 := sqrt2_sq
  constructor <;> nlinarith

private lemma alpha_bounds : (0 : ℝ) < α ∧ α < 1 := by
  have hs := sqrt2_pos
  have hb := sqrt2_bounds
  unfold α
  have h1 : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  have h2 : 1 / Real.sqrt 2 < 1 := by
    rw [div_lt_one hs]; linarith
  constructor <;> linarith

private lemma rho_bounds : (0 : ℝ) < ρ ∧ ρ < 1 := by
  have hb := sqrt2_bounds
  unfold ρ
  constructor <;> linarith

private lemma delta_bounds : (0 : ℝ) < δ ∧ δ < 1 := by
  have hb := sqrt2_bounds
  unfold δ
  constructor <;> linarith

private lemma alpha_plus_rho_bounds : (0 : ℝ) < α + ρ ∧ α + ρ < 1 := by
  have hs := sqrt2_pos
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hinv : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    field_simp [hs.ne']; linarith
  have hb := sqrt2_bounds
  unfold α ρ
  rw [hinv]
  constructor <;> linarith

private lemma mul_alpha_add_rho_ne_int (m : ℕ) (k : ℤ) :
    (m : ℝ) * α + ρ ≠ (k : ℝ) := by
  intro heq
  have hs := sqrt2_pos
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hinv : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    field_simp [hs.ne']; linarith
  unfold α ρ at heq
  rw [hinv] at heq
  have hlin : ((m : ℝ) + 2) * Real.sqrt 2 = 2 * (m : ℝ) + 3 - 2 * (k : ℝ) := by linarith
  have hsq_eq : (2 : ℝ) * ((m : ℝ) + 2) ^ 2 = (2 * (m : ℝ) + 3 - 2 * (k : ℝ)) ^ 2 := by
    calc (2 : ℝ) * ((m : ℝ) + 2) ^ 2
        = (((m : ℝ) + 2) * Real.sqrt 2) ^ 2 := by
          rw [mul_pow, sqrt2_sq]; ring
      _ = (2 * (m : ℝ) + 3 - 2 * (k : ℝ)) ^ 2 := by rw [hlin]
  have hint : (2 : ℤ) * ((m : ℤ) + 2) ^ 2 = (2 * (m : ℤ) + 3 - 2 * k) ^ 2 := by
    exact_mod_cast hsq_eq
  have heven : ((2 : ℤ) * ((m : ℤ) + 2) ^ 2) % 2 = 0 := by omega
  have hodd : ((2 * (m : ℤ) + 3 - 2 * k) ^ 2) % 2 = 1 := by
    set u : ℤ := (m : ℤ) + 1 - k
    have : 2 * (m : ℤ) + 3 - 2 * k = 2 * u + 1 := by omega
    rw [this]
    have hsq' : (2 * u + 1) ^ 2 = 2 * (2 * u ^ 2 + 2 * u) + 1 := by ring
    rw [hsq']; omega
  omega

private lemma floor_nonneg (m : ℕ) : (0 : ℤ) ≤ ⌊(m : ℝ) * α + ρ⌋ := by
  apply Int.floor_nonneg.mpr
  have ha := alpha_bounds.1
  have hr := rho_bounds.1
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  nlinarith

private lemma floor_le_self (m : ℕ) : ⌊(m : ℝ) * α + ρ⌋ ≤ (m : ℤ) := by
  have ha := alpha_bounds.2
  have hr := rho_bounds.2
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hlt : (m : ℝ) * α + ρ < (((m : ℤ) + 1 : ℤ) : ℝ) := by
    push_cast; nlinarith
  exact Int.lt_add_one_iff.mp (Int.floor_lt.mpr hlt)

private lemma sturmian_eq_zero_or_one (m : ℕ) :
    sturmian α ρ m = 0 ∨ sturmian α ρ m = 1 := by
  unfold sturmian
  have ha := alpha_bounds
  have h1 : (m : ℝ) * α + ρ < ((m + 1 : ℕ) : ℝ) * α + ρ := by
    push_cast; linarith
  have h2 : ((m + 1 : ℕ) : ℝ) * α + ρ < (m : ℝ) * α + ρ + 1 := by
    push_cast; linarith
  have hle : ⌊(m : ℝ) * α + ρ⌋ ≤ ⌊((m + 1 : ℕ) : ℝ) * α + ρ⌋ := Int.floor_mono h1.le
  have hlt : ⌊((m + 1 : ℕ) : ℝ) * α + ρ⌋ < ⌊(m : ℝ) * α + ρ⌋ + 2 := by
    have : ((m + 1 : ℕ) : ℝ) * α + ρ < ((⌊(m : ℝ) * α + ρ⌋ + 2 : ℤ) : ℝ) := by
      have hf := Int.lt_floor_add_one ((m : ℝ) * α + ρ)
      push_cast; linarith
    exact Int.floor_lt.mpr this
  omega

private noncomputable def sNat (m : ℕ) : ℕ := (sturmian α ρ m).toNat

private lemma sNat_cast (m : ℕ) : (sNat m : ℤ) = sturmian α ρ m := by
  unfold sNat
  rcases sturmian_eq_zero_or_one m with h | h <;> simp [h]

private noncomputable def L (m : ℕ) : ℕ :=
  1 + 3 * m - 2 * (⌊(m : ℝ) * α + ρ⌋).toNat

private lemma L_cast (m : ℕ) :
    (L m : ℝ) = 1 + 3 * (m : ℝ) - 2 * ((⌊(m : ℝ) * α + ρ⌋ : ℤ) : ℝ) := by
  have h0 := floor_nonneg m
  have hle := floor_le_self m
  have htoNat : ((⌊(m : ℝ) * α + ρ⌋).toNat : ℤ) = ⌊(m : ℝ) * α + ρ⌋ := Int.toNat_of_nonneg h0
  have hsub : 2 * (⌊(m : ℝ) * α + ρ⌋).toNat ≤ 1 + 3 * m := by omega
  unfold L
  rw [Nat.cast_sub hsub]
  push_cast
  have hreal : ((⌊(m : ℝ) * α + ρ⌋).toNat : ℝ) = (⌊(m : ℝ) * α + ρ⌋ : ℝ) := by
    exact_mod_cast htoNat
  rw [hreal]

/-- Core algebraic identity: `L(m) * α + ρ = (m - k) + δ * (1 - θ)` where
`k = ⌊m * α + ρ⌋` and `θ = m * α + ρ - k`. -/
private lemma L_mul_alpha_add_rho (m : ℕ) :
    let k : ℤ := ⌊(m : ℝ) * α + ρ⌋
    let θ : ℝ := (m : ℝ) * α + ρ - (k : ℝ)
    (L m : ℝ) * α + ρ = ((m : ℤ) - k : ℤ) + δ * (1 - θ) := by
  intro k θ
  have hs := sqrt2_pos
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hinv : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    field_simp [hs.ne']; linarith
  rw [L_cast m]
  dsimp only [θ, k]
  unfold α ρ δ
  rw [hinv]
  push_cast
  nlinarith [sqrt2_sq]

private lemma sNat_zero : sNat 0 = 0 := by
  have h1 : ⌊((0 : ℕ) : ℝ) * α + ρ⌋ = 0 := by
    rw [Int.floor_eq_iff]; have := rho_bounds; norm_num; constructor <;> linarith
  have h2 : ⌊((0 + 1 : ℕ) : ℝ) * α + ρ⌋ = 0 := by
    rw [Int.floor_eq_iff]; have := alpha_plus_rho_bounds; norm_num; constructor <;> linarith
  unfold sNat sturmian
  rw [h1, h2]; norm_num

private lemma step_zero (m : ℕ) (hm : sNat m = 0) :
    L (m + 1) = L m + 3 ∧ sNat (L m) = 0 ∧ sNat (L m + 1) = 0 ∧ sNat (L m + 2) = 1 := by
  set k : ℤ := ⌊(m : ℝ) * α + ρ⌋
  set θ : ℝ := (m : ℝ) * α + ρ - (k : ℝ)
  have hst : sturmian α ρ m = 0 := by rw [← sNat_cast m, hm]; rfl
  have hk_succ : ⌊((m + 1 : ℕ) : ℝ) * α + ρ⌋ = k := by
    unfold sturmian at hst; omega
  have hL_step : L (m + 1) = L m + 3 := by
    have h0 := floor_nonneg m
    have hle := floor_le_self m
    have htoNat : ((⌊(m : ℝ) * α + ρ⌋).toNat : ℤ) = k := Int.toNat_of_nonneg h0
    unfold L; rw [hk_succ]; omega
  have hθ_pos : 0 < θ := by
    have hge : 0 ≤ θ := sub_nonneg.mpr (Int.floor_le _)
    have hne : θ ≠ 0 := by
      intro h0
      exact mul_alpha_add_rho_ne_int m k (by dsimp only [θ] at h0; linarith)
    exact lt_of_le_of_ne hge hne.symm
  have hθ_lt1 : θ < 1 := by
    dsimp only [θ, k]; linarith [Int.lt_floor_add_one ((m : ℝ) * α + ρ)]
  have hθ_plus_α : θ + α < 1 := by
    have hlt := Int.lt_floor_add_one (((m + 1 : ℕ) : ℝ) * α + ρ)
    rw [hk_succ] at hlt
    dsimp only [θ]; push_cast at hlt; linarith
  have hbase : (L m : ℝ) * α + ρ = ((m : ℤ) - k : ℤ) + δ * (1 - θ) := L_mul_alpha_add_rho m
  push_cast at hbase
  have hs := sqrt2_pos
  have hinv : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hs.ne']; linarith
  have hδ_add_2α : δ + 2 * α = 1 := by unfold δ α; rw [hinv]; ring
  have hδα_add_3α : δ * α + 3 * α = 1 := by
    unfold δ α; rw [hinv]; nlinarith [sqrt2_sq]
  have hδ_pos := delta_bounds.1
  have hα_bounds := alpha_bounds
  have hf0 : ⌊(L m : ℝ) * α + ρ⌋ = (m : ℤ) - k := by
    rw [Int.floor_eq_iff, hbase]; push_cast
    constructor <;> nlinarith
  have hf1 : ⌊((L m + 1 : ℕ) : ℝ) * α + ρ⌋ = (m : ℤ) - k := by
    rw [Int.floor_eq_iff]
    have h1 : ((L m + 1 : ℕ) : ℝ) * α + ρ = ((m : ℤ) - k : ℤ) + (δ * (1 - θ) + α) := by
      push_cast; linarith
    rw [h1]; push_cast
    constructor <;> nlinarith
  have hf2 : ⌊((L m + 2 : ℕ) : ℝ) * α + ρ⌋ = (m : ℤ) - k := by
    rw [Int.floor_eq_iff]
    have h2 : ((L m + 2 : ℕ) : ℝ) * α + ρ = ((m : ℤ) - k : ℤ) + (δ * (1 - θ) + 2 * α) := by
      push_cast; linarith
    rw [h2]; push_cast
    constructor <;> nlinarith
  have hf3 : ⌊((L m + 3 : ℕ) : ℝ) * α + ρ⌋ = (m : ℤ) - k + 1 := by
    rw [Int.floor_eq_iff]
    have h3 : ((L m + 3 : ℕ) : ℝ) * α + ρ = ((m : ℤ) - k : ℤ) + (δ * (1 - θ) + 3 * α) := by
      push_cast; linarith
    rw [h3]; push_cast
    constructor <;> nlinarith
  refine ⟨hL_step, ?_, ?_, ?_⟩
  · unfold sNat sturmian; rw [hf0, hf1]; norm_num
  · unfold sNat sturmian; rw [hf1, show L m + 1 + 1 = L m + 2 by omega, hf2]; norm_num
  · unfold sNat sturmian; rw [hf2, show L m + 2 + 1 = L m + 3 by omega, hf3]; norm_num

private lemma step_one (m : ℕ) (hm : sNat m = 1) :
    L (m + 1) = L m + 1 ∧ sNat (L m) = 0 := by
  set k : ℤ := ⌊(m : ℝ) * α + ρ⌋
  set θ : ℝ := (m : ℝ) * α + ρ - (k : ℝ)
  have hst : sturmian α ρ m = 1 := by rw [← sNat_cast m, hm]; rfl
  have hk_succ : ⌊((m + 1 : ℕ) : ℝ) * α + ρ⌋ = k + 1 := by
    unfold sturmian at hst; omega
  have hL_step : L (m + 1) = L m + 1 := by
    have h0 := floor_nonneg m
    have hle := floor_le_self m
    have htoNat : ((⌊(m : ℝ) * α + ρ⌋).toNat : ℤ) = k := Int.toNat_of_nonneg h0
    have htoNat1 : ((k + 1 : ℤ).toNat : ℤ) = k + 1 := Int.toNat_of_nonneg (by omega)
    unfold L; rw [hk_succ]; omega
  have hθ_lt1 : θ < 1 := by
    dsimp only [θ, k]; linarith [Int.lt_floor_add_one ((m : ℝ) * α + ρ)]
  have hθ_plus_α : 1 ≤ θ + α := by
    have hle := Int.floor_le (((m + 1 : ℕ) : ℝ) * α + ρ)
    rw [hk_succ] at hle
    dsimp only [θ]; push_cast at hle; linarith
  have hbase : (L m : ℝ) * α + ρ = ((m : ℤ) - k : ℤ) + δ * (1 - θ) := L_mul_alpha_add_rho m
  push_cast at hbase
  have hs := sqrt2_pos
  have hinv : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hs.ne']; linarith
  have hδα_add_α : δ * α + α = δ := by
    unfold δ α; rw [hinv]; nlinarith [sqrt2_sq]
  have hδ_bounds := delta_bounds
  have hα_bounds := alpha_bounds
  have hf0 : ⌊(L m : ℝ) * α + ρ⌋ = (m : ℤ) - k := by
    rw [Int.floor_eq_iff, hbase]; push_cast
    constructor <;> nlinarith
  have hf1 : ⌊((L m + 1 : ℕ) : ℝ) * α + ρ⌋ = (m : ℤ) - k := by
    rw [Int.floor_eq_iff]
    have h1 : ((L m + 1 : ℕ) : ℝ) * α + ρ = ((m : ℤ) - k : ℤ) + (δ * (1 - θ) + α) := by
      push_cast; linarith
    rw [h1]; push_cast
    constructor <;> nlinarith
  refine ⟨hL_step, ?_⟩
  unfold sNat sturmian; rw [hf0, hf1]; norm_num

private noncomputable def sturmList (M : ℕ) : List ℕ :=
  (List.range M).map sNat

private lemma sturmList_succ (M : ℕ) :
    sturmList (M + 1) = sturmList M ++ [sNat M] := by
  unfold sturmList
  rw [List.range_succ, List.map_append, List.map_singleton]

private lemma sturmList_morph (M : ℕ) :
    0 :: pellMorph (sturmList M) = sturmList (L M) := by
  induction M with
  | zero =>
    have hL0 : L 0 = 1 := by
      unfold L
      have hf : ⌊((0 : ℕ) : ℝ) * α + ρ⌋ = 0 := by
        rw [Int.floor_eq_iff]; have := rho_bounds; norm_num; constructor <;> linarith
      rw [hf]; norm_num
    rw [hL0]
    simp [sturmList, pellMorph, sNat_zero]
  | succ M ih =>
    rw [sturmList_succ]
    have hflat : pellMorph (sturmList M ++ [sNat M]) =
        pellMorph (sturmList M) ++ pellMorph [sNat M] := by
      unfold pellMorph; exact List.flatMap_append
    rw [hflat, ← List.cons_append, ih]
    have h01 : sNat M = 0 ∨ sNat M = 1 := by
      rcases sturmian_eq_zero_or_one M with h | h
      · left; unfold sNat; rw [h]; rfl
      · right; unfold sNat; rw [h]; rfl
    rcases h01 with h0 | h1
    · rcases step_zero M h0 with ⟨hL, hs0, hs1, hs2⟩
      rw [hL, h0]
      simp only [pellMorph, List.flatMap_cons, List.flatMap_nil, List.append_nil, ↓reduceIte]
      rw [sturmList_succ, sturmList_succ, sturmList_succ, hs0, hs1, hs2]
      simp [List.append_assoc]
    · rcases step_one M h1 with ⟨hL, hs0⟩
      rw [hL, h1]
      simp only [pellMorph, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        show ¬ (1 = 0) by decide, ↓reduceIte]
      rw [sturmList_succ, hs0]

private lemma prefixConcat_succ_eq (k : ℕ) :
    prefixConcat (k + 1) = 0 :: pellMorph (prefixConcat k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change prefixConcat (k + 1) ++ pellMorph (segment (k + 1)) =
      0 :: pellMorph (prefixConcat k ++ segment (k + 1))
    rw [ih, List.cons_append]
    congr 1
    unfold pellMorph
    exact List.flatMap_append.symm

private lemma prefixConcat_eq_sturmList (k : ℕ) :
    prefixConcat k = sturmList (prefixConcat k).length := by
  induction k with
  | zero =>
    change [0] = sturmList 1
    simp [sturmList, sNat_zero]
  | succ k ih =>
    have h1 : prefixConcat (k + 1) = sturmList (L (prefixConcat k).length) := by
      rw [prefixConcat_succ_eq]
      conv_lhs => rw [ih]
      rw [sturmList_morph]
    have hlen : (prefixConcat (k + 1)).length = L (prefixConcat k).length := by
      rw [h1]; simp [sturmList]
    rw [hlen, h1]

private lemma segment_length_pos (k : ℕ) : 1 ≤ (segment k).length := by
  induction k with
  | zero => simp [segment]
  | succ k ih =>
    change 1 ≤ (pellMorph (segment k)).length
    cases h : segment k with
    | nil => rw [h] at ih; simp at ih
    | cons b bs =>
      unfold pellMorph
      rw [List.flatMap_cons, List.length_append]
      split_ifs
      · simp; omega
      · simp

private lemma prefixConcat_length_ge (k : ℕ) : k + 1 ≤ (prefixConcat k).length := by
  induction k with
  | zero => simp [prefixConcat, segment]
  | succ k ih =>
    change k + 2 ≤ (prefixConcat k ++ segment (k + 1)).length
    rw [List.length_append]
    have := segment_length_pos (k + 1)
    omega

private lemma main_proof :
    ∀ n ≥ 1,
      (a n : ℤ) = sturmian (1 - 1 / Real.sqrt 2) (3 / 2 - Real.sqrt 2) (n - 1) := by
  intro n hn
  unfold a
  rw [if_neg (by omega)]
  have hlen : n - 1 < (prefixConcat n).length := by
    have := prefixConcat_length_ge n; omega
  rw [prefixConcat_eq_sturmList n]
  unfold sturmList
  have hget : ((List.range (prefixConcat n).length).map sNat).getD (n - 1) 0 = sNat (n - 1) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlen]
    rfl
  rw [hget]
  exact sNat_cast (n - 1)

end OMA.S_oeis_a320926.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a320926.main :=
  OMA.S_oeis_a320926.Proof.main_proof

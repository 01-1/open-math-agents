import OMAStatements.S_mo_384382

/-!
Disproof of `mo-384382`: Not every finite simple group belongs to `InC`.

Counterexample: `G = SL(2, F₈)`, a finite simple group of order `504 = 21 * 24`.
We prove that for the factorization `21 * 24 = 504`, no proper subgroup `H < G` has index dividing
`21` or `24` (equivalently, `24 ∣ |H|` or `21 ∣ |H|`):

* If `24 ∣ |H|`, then `H` contains a Sylow 2-subgroup `P` of `G` (order `8`) and `3 ∣ |H|`. Every
  Sylow 2-subgroup of `G` has normalizer of order `56` (`3 ∤ 56`), so `3 ∣ n₂(H)` and `n₂(H) > 1`.
  For distinct Sylow 2-subgroups `P ≠ Q` of `G`, `P ∩ N_G(Q) = ⊥`, so `P` acts freely on the
  remaining `n₂(H) - 1` Sylow 2-subgroups of `H`, giving `8 ∣ (n₂(H) - 1)`. Together with
  `n₂(H) ≤ n₂(G) = 9`, this forces `n₂(H) = 9`, so `H` contains all Sylow 2-subgroups of `G`,
  whose join is a nontrivial normal subgroup of the simple group `G`, hence `H = ⊤`.
* If `21 ∣ |H|`, then `H` contains a Sylow 7-subgroup `Q` of `G` (order `7`) and `3 ∣ |H|`. Every
  Sylow 7-subgroup of `G` has normalizer of order `14` (`3 ∤ 14`), so `3 ∣ n₇(H)`, `n₇(H) ∣ 72`,
  `n₇(H) ≡ 1 [MOD 7]`, and `n₇(H) ≤ n₇(G) = 36`. The only such integer is `36 = n₇(G)`, so `H`
  contains all Sylow 7-subgroups of `G`, whence again `H = ⊤`.
-/

namespace OMA.P_mo_384382

noncomputable section

open Matrix
open scoped Pointwise

private abbrev F8 : Type := GaloisField 2 3
private abbrev G : Type := SpecialLinearGroup (Fin 2) F8

private lemma card_F8 : Nat.card F8 = 8 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa using GaloisField.card 2 3 (by decide)

private lemma f8_two : (2 : F8) = 0 := CharTwo.two_eq_zero
private lemma f8_add_self (x : F8) : x + x = 0 := CharTwo.add_self_eq_zero x
private lemma f8_neg_eq (x : F8) : -x = x := CharTwo.neg_eq x
private lemma f8_sub_eq_add (x y : F8) : x - y = x + y := CharTwo.sub_eq_add x y

private lemma f8_pow_seven {x : F8} (hx : x ≠ 0) : x ^ 7 = 1 := by
  let : Fintype F8 := Fintype.ofFinite F8
  have hcard : Fintype.card F8 = 8 := by rw [← Nat.card_eq_fintype_card, card_F8]
  simpa [hcard] using FiniteField.pow_card_sub_one_eq_one x hx

private lemma f8_sq_eq_one {x : F8} (h : x ^ 2 = 1) : x = 1 := by
  have h0 : (x + 1) ^ 2 = 0 := by
    calc (x + 1) ^ 2 = x ^ 2 + 2 * x + 1 := by ring
      _ = 1 + 0 + 1 := by rw [h, f8_two, zero_mul]
      _ = 0 := by rw [add_zero, f8_add_self]
  have h1 : x + 1 = 0 := eq_zero_of_pow_eq_zero h0
  calc x = x + (1 + 1) := by rw [f8_add_self, add_zero]
    _ = (x + 1) + 1 := by ring
    _ = 1 := by rw [h1, zero_add]

private lemma f8_exists_sq {x : F8} (hx : x ≠ 0) : ∃ a : F8, a ≠ 0 ∧ a ^ 2 = x := by
  refine ⟨x ^ 4, pow_ne_zero 4 hx, ?_⟩
  calc (x ^ 4) ^ 2 = x ^ 7 * x := by ring
    _ = x := by rw [f8_pow_seven hx, one_mul]

private lemma f8_exists_ne_zero_one : ∃ u : F8, u ≠ 0 ∧ u ≠ 1 := by
  classical
  by_contra h
  push Not at h
  have hcard : Nat.card F8 ≤ Nat.card Bool := by
    refine Nat.card_le_card_of_injective (fun x : F8 => decide (x = 0)) ?_
    intro x y hxy
    by_cases hx : x = 0 <;> by_cases hy : y = 0
    · exact hx.trans hy.symm
    · simp [hx, hy] at hxy
    · simp [hx, hy] at hxy
    · exact (h x hx).trans (h y hy).symm
  rw [card_F8] at hcard
  simp at hcard

private lemma G_ext {g h : G}
    (h00 : g.1 0 0 = h.1 0 0) (h01 : g.1 0 1 = h.1 0 1)
    (h10 : g.1 1 0 = h.1 1 0) (h11 : g.1 1 1 = h.1 1 1) : g = h := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> assumption

private lemma det_eq (g : G) : g.1 0 0 * g.1 1 1 + g.1 0 1 * g.1 1 0 = 1 := by
  have h := g.2
  rw [Matrix.det_fin_two, f8_sub_eq_add] at h
  exact h

private lemma inv_00 (g : G) : (g⁻¹).1 0 0 = g.1 1 1 := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; rfl

private lemma inv_01 (g : G) : (g⁻¹).1 0 1 = g.1 0 1 := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; simp [f8_neg_eq]

private lemma inv_10 (g : G) : (g⁻¹).1 1 0 = g.1 1 0 := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; simp [f8_neg_eq]

private lemma inv_11 (g : G) : (g⁻¹).1 1 1 = g.1 0 0 := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; rfl

private lemma mul_entry (g h : G) (i j : Fin 2) :
    (g * h).1 i j = g.1 i 0 * h.1 0 j + g.1 i 1 * h.1 1 j := by
  change (g.1 * h.1) i j = _
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private def mkSL (a b c d : F8) (h : a * d + b * c = 1) : G :=
  ⟨!![a, b; c, d], by simp [Matrix.det_fin_two, f8_sub_eq_add, h]⟩

private lemma mkSL_00 (a b c d : F8) (h) : (mkSL a b c d h).1 0 0 = a := rfl
private lemma mkSL_01 (a b c d : F8) (h) : (mkSL a b c d h).1 0 1 = b := rfl
private lemma mkSL_10 (a b c d : F8) (h) : (mkSL a b c d h).1 1 0 = c := rfl
private lemma mkSL_11 (a b c d : F8) (h) : (mkSL a b c d h).1 1 1 = d := rfl

private def U (t : F8) : G := mkSL 1 t 0 1 (by simp)
private def L (t : F8) : G := mkSL 1 0 t 1 (by simp)
private def W : G := mkSL 0 1 1 0 (by simp)
private def D (a : F8) (ha : a ≠ 0) : G := mkSL a 0 0 a⁻¹ (by simp [mul_inv_cancel₀ ha])

private lemma U_00 (t : F8) : (U t).1 0 0 = 1 := rfl
private lemma U_01 (t : F8) : (U t).1 0 1 = t := rfl
private lemma U_10 (t : F8) : (U t).1 1 0 = 0 := rfl
private lemma U_11 (t : F8) : (U t).1 1 1 = 1 := rfl

private lemma L_00 (t : F8) : (L t).1 0 0 = 1 := rfl
private lemma L_01 (t : F8) : (L t).1 0 1 = 0 := rfl
private lemma L_10 (t : F8) : (L t).1 1 0 = t := rfl
private lemma L_11 (t : F8) : (L t).1 1 1 = 1 := rfl

private lemma W_00 : W.1 0 0 = 0 := rfl
private lemma W_01 : W.1 0 1 = 1 := rfl
private lemma W_10 : W.1 1 0 = 1 := rfl
private lemma W_11 : W.1 1 1 = 0 := rfl

private lemma D_00 (a : F8) (ha : a ≠ 0) : (D a ha).1 0 0 = a := rfl
private lemma D_01 (a : F8) (ha : a ≠ 0) : (D a ha).1 0 1 = 0 := rfl
private lemma D_10 (a : F8) (ha : a ≠ 0) : (D a ha).1 1 0 = 0 := rfl
private lemma D_11 (a : F8) (ha : a ≠ 0) : (D a ha).1 1 1 = a⁻¹ := rfl

private lemma one_00 : (1 : G).1 0 0 = 1 := rfl
private lemma one_01 : (1 : G).1 0 1 = 0 := rfl
private lemma one_10 : (1 : G).1 1 0 = 0 := rfl
private lemma one_11 : (1 : G).1 1 1 = 1 := rfl

private lemma U_zero : U 0 = 1 := G_ext rfl rfl rfl rfl

private lemma U_mul (s t : F8) : U s * U t = U (s + t) := by
  apply G_ext <;> simp [mul_entry, U_00, U_01, U_10, U_11, add_comm]

private lemma U_inv (t : F8) : (U t)⁻¹ = U t := by
  apply G_ext <;> simp [inv_00, inv_01, inv_10, inv_11, U_00, U_01, U_10, U_11]

private lemma L_mul (s t : F8) : L s * L t = L (s + t) := by
  apply G_ext <;> simp [mul_entry, L_00, L_01, L_10, L_11, add_comm]

private lemma L_self_mul (t : F8) : L t * L t = 1 := by
  rw [L_mul, f8_add_self]
  exact G_ext rfl rfl rfl rfl

private lemma W_inv : W⁻¹ = W := by
  apply G_ext <;> simp [inv_00, inv_01, inv_10, inv_11, W_00, W_01, W_10, W_11]

private lemma D_inv (a : F8) (ha : a ≠ 0) : (D a ha)⁻¹ = D a⁻¹ (inv_ne_zero ha) := by
  apply G_ext <;> simp [inv_00, inv_01, inv_10, inv_11, D_00, D_01, D_10, D_11]

private lemma conj_W_U (t : F8) : W * U t * W⁻¹ = L t := by
  rw [W_inv]
  apply G_ext <;> simp [mul_entry, W_00, W_01, W_10, W_11, U_00, U_01, U_10, U_11,
    L_00, L_01, L_10, L_11]

private lemma conj_D_U (a : F8) (ha : a ≠ 0) (t : F8) :
    D a ha * U t * (D a ha)⁻¹ = U (a ^ 2 * t) := by
  rw [D_inv]
  apply G_ext <;> simp [mul_entry, D_00, D_01, D_10, D_11, U_00, U_01, U_10, U_11,
    mul_inv_cancel₀ ha, inv_mul_cancel₀ ha, pow_two]
  ring

private lemma card_G : Nat.card G = 504 := by
  classical
  let toFun : G → {p : F8 × F8 // p ≠ (0, 0)} × F8 := fun g =>
    (⟨(g.1 0 0, g.1 0 1), by
        intro hp
        have h0 : g.1 0 0 = 0 := congrArg Prod.fst hp
        have h1 : g.1 0 1 = 0 := congrArg Prod.snd hp
        have hd := det_eq g
        rw [h0, h1] at hd
        simp at hd⟩,
      if g.1 0 0 ≠ 0 then g.1 1 0 else g.1 1 1)
  let invFun : {p : F8 × F8 // p ≠ (0, 0)} × F8 → G := fun ⟨⟨⟨a, b⟩, hab⟩, t⟩ =>
    if ha : a ≠ 0 then
      mkSL a b t ((1 + b * t) / a) (by
        rw [mul_div_cancel₀ _ ha, add_assoc, f8_add_self, add_zero])
    else
      have hb : b ≠ 0 := fun hb0 => hab (Prod.ext (not_not.mp ha) hb0)
      mkSL a b b⁻¹ t (by
        rw [not_not.mp ha, zero_mul, zero_add, mul_inv_cancel₀ hb])
  have e : G ≃ {p : F8 × F8 // p ≠ (0, 0)} × F8 :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun g => by
        by_cases ha : g.1 0 0 ≠ 0
        · have hd := det_eq g
          have hd' : g.1 1 1 = (1 + g.1 0 1 * g.1 1 0) / g.1 0 0 := by
            apply eq_div_of_mul_eq ha
            calc g.1 1 1 * g.1 0 0
                = (g.1 0 0 * g.1 1 1 + g.1 0 1 * g.1 1 0) + g.1 0 1 * g.1 1 0 := by
                    rw [add_assoc, f8_add_self, add_zero, mul_comm]
              _ = 1 + g.1 0 1 * g.1 1 0 := by rw [hd]
          apply G_ext
          · simp [toFun, invFun, ha, mkSL_00]
          · simp [toFun, invFun, ha, mkSL_01]
          · simp [toFun, invFun, ha, mkSL_10]
          · simp [toFun, invFun, ha, mkSL_11, hd']
        · have ha0 : g.1 0 0 = 0 := not_not.mp ha
          have hd := det_eq g
          rw [ha0, zero_mul, zero_add] at hd
          have hc : g.1 1 0 = (g.1 0 1)⁻¹ := eq_inv_of_mul_eq_one_right hd
          apply G_ext
          · simp [toFun, invFun, ha0, mkSL_00]
          · simp [toFun, invFun, ha0, mkSL_01]
          · simp [toFun, invFun, ha0, mkSL_10, hc]
          · simp [toFun, invFun, ha0, mkSL_11]
      right_inv := fun ⟨⟨⟨a, b⟩, hab⟩, t⟩ => by
        by_cases ha : a ≠ 0
        · apply Prod.ext
          · apply Subtype.ext
            simp [toFun, invFun, ha, mkSL_00, mkSL_01]
          · simp [toFun, invFun, ha, mkSL_00, mkSL_10]
        · have ha0 : a = 0 := not_not.mp ha
          apply Prod.ext
          · apply Subtype.ext
            simp [toFun, invFun, ha0, mkSL_00, mkSL_01]
          · simp [toFun, invFun, ha0, mkSL_00, mkSL_11] }
  rw [Nat.card_congr e, Nat.card_prod]
  let : Fintype F8 := Fintype.ofFinite F8
  have hF8 : Fintype.card F8 = 8 := by rw [← Nat.card_eq_fintype_card, card_F8]
  have h1 : Nat.card {p : F8 × F8 // p ≠ (0, 0)} = 63 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_prod,
      Fintype.card_subtype_eq, hF8]
  rw [h1, card_F8]

private lemma fac_504_2 : (504 : ℕ).factorization 2 = 3 := by
  have h : (504 : ℕ) = 2 ^ 3 * 63 := by norm_num
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 63), add_zero]

private lemma fac_504_7 : (504 : ℕ).factorization 7 = 1 := by
  have h : (504 : ℕ) = 7 * 72 := by norm_num
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
    Nat.Prime.factorization_self (by decide : Nat.Prime 7),
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 7 ∣ 72), add_zero]

private lemma mem_closure_UL (g : G) :
    g ∈ Subgroup.closure (Set.range U ∪ Set.range L) := by
  have hU : ∀ t, U t ∈ Subgroup.closure (Set.range U ∪ Set.range L) :=
    fun t => Subgroup.subset_closure (Or.inl ⟨t, rfl⟩)
  have hL : ∀ t, L t ∈ Subgroup.closure (Set.range U ∪ Set.range L) :=
    fun t => Subgroup.subset_closure (Or.inr ⟨t, rfl⟩)
  have hnonzero : ∀ h : G, h.1 1 0 ≠ 0 → h ∈ Subgroup.closure (Set.range U ∪ Set.range L) := by
    intro h hc
    set a := h.1 0 0
    set b := h.1 0 1
    set c := h.1 1 0
    set d := h.1 1 1
    let x := (a + 1) / c
    let y := (d + 1) / c
    have hxc : 1 + x * c = a := by
      calc 1 + x * c = 1 + (a + 1) := by rw [div_mul_cancel₀ _ hc]
        _ = a + (1 + 1) := by ring
        _ = a := by rw [f8_add_self, add_zero]
    have heq : U x * L c * U y = h := by
      apply G_ext
      · simp only [mul_entry, U_00, U_01, U_10, U_11, L_00, L_01, L_10, L_11,
          mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
        exact hxc
      · simp only [mul_entry, U_00, U_01, U_10, U_11, L_00, L_01, L_10, L_11,
          mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
        rw [hxc]
        have hd := det_eq h
        have hbc : b * c = a * d + 1 := by
          calc b * c = (a * d + b * c) + a * d := by
                rw [add_comm (a * d), add_assoc, f8_add_self, add_zero]
            _ = 1 + a * d := by rw [hd]
            _ = a * d + 1 := add_comm _ _
        calc a * y + x = (a * (d + 1) + (a + 1)) / c := by
              simp only [x, y]; rw [← mul_div_assoc, ← add_div]
          _ = (a * d + 2 * a + 1) / c := by ring
          _ = (a * d + 1) / c := by rw [f8_two, zero_mul, add_zero]
          _ = (b * c) / c := by rw [hbc]
          _ = b := mul_div_cancel_right₀ b hc
      · simp [mul_entry, U_00, U_01, U_10, U_11, L_00, L_01, L_10, L_11, c]
      · simp only [mul_entry, U_00, U_01, U_10, U_11, L_00, L_01, L_10, L_11,
          mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
        calc c * y + 1 = (d + 1) + 1 := by rw [mul_div_cancel₀ _ hc]
          _ = d + (1 + 1) := by ring
          _ = d := by rw [f8_add_self, add_zero]
    rw [← heq]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (hU x) (hL c)) (hU y)
  by_cases hc : g.1 1 0 ≠ 0
  · exact hnonzero g hc
  · have hc0 : g.1 1 0 = 0 := not_not.mp hc
    have ha0 : g.1 0 0 ≠ 0 := by
      have hd := det_eq g
      rw [hc0, mul_zero, add_zero] at hd
      exact left_ne_zero_of_mul_eq_one hd
    have hLg : (L 1 * g).1 1 0 ≠ 0 := by
      rw [mul_entry, L_10, L_11, hc0]
      simpa using ha0
    have hmem := hnonzero (L 1 * g) hLg
    have heq : g = L 1 * (L 1 * g) := by rw [← mul_assoc, L_self_mul, one_mul]
    rw [heq]
    exact Subgroup.mul_mem _ (hL 1) hmem

private lemma conj_upper_U (k : G) (hkc : k.1 1 0 = 0) (t : F8) :
    k * U t * k⁻¹ = U ((k.1 0 0) ^ 2 * t) := by
  have hd := det_eq k
  rw [hkc, mul_zero, add_zero] at hd
  have ha0 : k.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hd
  have hd_eq : k.1 1 1 = (k.1 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hd
  apply G_ext
  · simp [mul_entry, inv_00, inv_01, inv_10, inv_11, U_00, U_01, U_10, U_11,
      hkc, hd_eq, mul_inv_cancel₀ ha0]
  · simp only [mul_entry, inv_00, inv_01, inv_10, inv_11, U_00, U_01, U_10, U_11,
      hkc, hd_eq, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
    calc k.1 0 0 * k.1 0 1 + (k.1 0 0 * t + k.1 0 1) * k.1 0 0
        = (k.1 0 0) ^ 2 * t + 2 * (k.1 0 0 * k.1 0 1) := by ring
      _ = (k.1 0 0) ^ 2 * t := by rw [f8_two, zero_mul, add_zero]
  · simp [mul_entry, inv_00, inv_01, inv_10, inv_11, U_00, U_01, U_10, U_11, hkc, hd_eq]
  · simp [mul_entry, inv_00, inv_01, inv_10, inv_11, U_00, U_01, U_10, U_11,
      hkc, hd_eq, inv_mul_cancel₀ ha0]

private lemma isSimple_G : IsSimpleGroup G := by
  have : Nontrivial G := by
    refine ⟨⟨U 1, 1, ?_⟩⟩
    intro h
    have h01 := congrArg (fun x : G => x.1 0 1) h
    rw [U_01, one_01] at h01
    exact one_ne_zero h01
  refine ⟨fun N hN => ?_⟩
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  right
  have htop_of_U : ∀ t : F8, t ≠ 0 → U t ∈ N → N = ⊤ := by
    intro t ht hUt
    obtain ⟨a, ha, ha2⟩ := f8_exists_sq (inv_ne_zero ht)
    have hU1 : U 1 ∈ N := by
      have hconj := hN.conj_mem (U t) hUt (D a ha)
      rw [conj_D_U, ha2, inv_mul_cancel₀ ht] at hconj
      exact hconj
    have hUall : ∀ s : F8, U s ∈ N := by
      intro s
      by_cases hs : s = 0
      · rw [hs, U_zero]; exact N.one_mem
      · obtain ⟨b, hb, hb2⟩ := f8_exists_sq hs
        have hconj := hN.conj_mem (U 1) hU1 (D b hb)
        rw [conj_D_U, mul_one, hb2] at hconj
        exact hconj
    have hLall : ∀ s : F8, L s ∈ N := by
      intro s
      have hconj := hN.conj_mem (U s) (hUall s) W
      rw [conj_W_U] at hconj
      exact hconj
    rw [eq_top_iff]
    intro g _
    have hsub : Subgroup.closure (Set.range U ∪ Set.range L) ≤ N := by
      rw [Subgroup.closure_le]
      rintro x (⟨s, rfl⟩ | ⟨s, rfl⟩)
      · exact hUall s
      · exact hLall s
    exact hsub (mem_closure_UL g)
  have htop_of_upper : ∀ k ∈ N, k ≠ 1 → k.1 1 0 = 0 → N = ⊤ := by
    intro k hk hkne hkc
    set a := k.1 0 0
    set b := k.1 0 1
    have hd := det_eq k
    rw [hkc, mul_zero, add_zero] at hd
    have hd_eq : k.1 1 1 = a⁻¹ := eq_inv_of_mul_eq_one_right hd
    by_cases ha1 : a = 1
    · have hkU : k = U b := by
        apply G_ext
        · exact ha1
        · rfl
        · exact hkc
        · rw [hd_eq, ha1, inv_one]; rfl
      have hb0 : b ≠ 0 := fun hb0 => hkne (by rw [hkU, hb0, U_zero])
      exact htop_of_U b hb0 (hkU ▸ hk)
    · have hcomm : k * U 1 * k⁻¹ * (U 1)⁻¹ ∈ N := by
        have h1 : U 1 * k⁻¹ * (U 1)⁻¹ ∈ N := hN.conj_mem k⁻¹ (N.inv_mem hk) (U 1)
        simpa [mul_assoc] using N.mul_mem hk h1
      rw [conj_upper_U k hkc 1, mul_one, U_inv, U_mul] at hcomm
      have hne : a ^ 2 + 1 ≠ 0 := by
        intro h0
        have hsq : a ^ 2 = 1 := by
          calc a ^ 2 = (a ^ 2 + 1) + 1 := by rw [add_assoc, f8_add_self, add_zero]
            _ = 1 := by rw [h0, zero_add]
        exact ha1 (f8_sq_eq_one hsq)
      exact htop_of_U (a ^ 2 + 1) hne hcomm
  obtain ⟨g, hgN, hgne⟩ : ∃ g ∈ N, g ≠ 1 := by
    by_contra h
    push Not at h
    apply hbot
    ext x
    exact ⟨fun hx => h x hx, fun hx => by rw [Subgroup.mem_bot.mp hx]; exact N.one_mem⟩
  by_cases hc : g.1 1 0 = 0
  · exact htop_of_upper g hgN hgne hc
  · set c := g.1 1 0
    set a := g.1 0 0
    let g' := U (a / c) * g * (U (a / c))⁻¹
    have hg'N : g' ∈ N := hN.conj_mem g hgN (U (a / c))
    have hg'00 : g'.1 0 0 = 0 := by
      simp only [g', U_inv, mul_entry, U_00, U_01, U_10, U_11,
        mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
      rw [div_mul_cancel₀ _ hc, f8_add_self]
    have hg'det : g'.1 0 1 * g'.1 1 0 = 1 := by
      have hd := det_eq g'
      rw [hg'00, zero_mul, zero_add] at hd
      exact hd
    obtain ⟨u, hu0, hu1⟩ := f8_exists_ne_zero_one
    let h := D u hu0
    let k := g' * h * g'⁻¹ * h⁻¹
    have hkN : k ∈ N := by
      have h1 : h * g'⁻¹ * h⁻¹ ∈ N := hN.conj_mem g'⁻¹ (N.inv_mem hg'N) h
      simpa [k, mul_assoc] using N.mul_mem hg'N h1
    have hk01 : k.1 0 1 = 0 := by
      simp [k, h, D_inv, mul_entry, inv_00, inv_01, inv_10, inv_11,
        D_00, D_01, D_10, D_11, hg'00]
    have hk11 : k.1 1 1 = u ^ 2 := by
      simp only [k, h, D_inv, mul_entry, inv_00, inv_01, inv_10, inv_11,
        D_00, D_01, D_10, D_11, hg'00, inv_inv, mul_zero, zero_mul, add_zero, zero_add]
      calc g'.1 1 0 * u * g'.1 0 1 * u
          = (g'.1 0 1 * g'.1 1 0) * u ^ 2 := by ring
        _ = u ^ 2 := by rw [hg'det, one_mul]
    let k' := W * k * W⁻¹
    have hk'N : k' ∈ N := hN.conj_mem k hkN W
    have hk'10 : k'.1 1 0 = 0 := by
      simp [k', W_inv, mul_entry, W_00, W_01, W_10, W_11, hk01]
    have hk'00 : k'.1 0 0 = u ^ 2 := by
      simp [k', W_inv, mul_entry, W_00, W_01, W_10, W_11, hk11]
    have hk'ne : k' ≠ 1 := by
      intro heq
      have h00 : k'.1 0 0 = 1 := by rw [heq]; rfl
      rw [hk'00] at h00
      exact hu1 (f8_sq_eq_one h00)
    exact htop_of_upper k' hk'N hk'ne hk'10

/-! ### Sylow 2-subgroup `P₀` and its normalizer -/

private def P0Sub : Subgroup G where
  carrier := Set.range U
  one_mem' := ⟨0, U_zero⟩
  mul_mem' := by rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩; exact ⟨s + t, (U_mul s t).symm⟩
  inv_mem' := by rintro _ ⟨s, rfl⟩; exact ⟨s, (U_inv s).symm⟩

private lemma card_P0Sub : Nat.card P0Sub = 8 := by
  have e : F8 ≃ P0Sub :=
    { toFun := fun t => ⟨U t, ⟨t, rfl⟩⟩
      invFun := fun x => x.1.1 0 1
      left_inv := fun t => U_01 t
      right_inv := fun ⟨x, ⟨t, ht⟩⟩ => by subst ht; apply Subtype.ext; rfl }
  rw [← Nat.card_congr e, card_F8]

private def P0 : Sylow 2 G :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  Sylow.ofCard P0Sub (by rw [card_P0Sub, card_G, fac_504_2]; norm_num)

private lemma mem_normalizer_P0_iff (g : G) :
    g ∈ Subgroup.normalizer ((P0 : Subgroup G) : Set G) ↔ g.1 1 0 = 0 := by
  constructor
  · intro hg
    have hmem : g * U 1 * g⁻¹ ∈ P0Sub :=
      (Subgroup.mem_normalizer_iff.mp hg (U 1)).mp ⟨1, rfl⟩
    rcases hmem with ⟨t, ht⟩
    have h10 := congrArg (fun x : G => x.1 1 0) ht
    have hcalc : (g * U 1 * g⁻¹).1 1 0 = (g.1 1 0) ^ 2 := by
      simp only [mul_entry, inv_00, inv_01, inv_10, inv_11, U_00, U_01, U_10, U_11,
        mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
      calc g.1 1 0 * g.1 1 1 + (g.1 1 0 + g.1 1 1) * g.1 1 0
          = (g.1 1 0) ^ 2 + 2 * (g.1 1 0 * g.1 1 1) := by ring
        _ = (g.1 1 0) ^ 2 := by rw [f8_two, zero_mul, add_zero]
    rw [← h10, U_10] at hcalc
    exact eq_zero_of_pow_eq_zero hcalc.symm
  · intro hc
    rw [Subgroup.mem_normalizer_iff]
    intro x
    have hginv : g⁻¹.1 1 0 = 0 := by rw [inv_10]; exact hc
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨(g.1 0 0) ^ 2 * t, (conj_upper_U g hc t).symm⟩
    · intro hx
      rcases hx with ⟨t, ht⟩
      have h1 : g⁻¹ * (g * x * g⁻¹) * (g⁻¹)⁻¹ = U ((g⁻¹.1 0 0) ^ 2 * t) := by
        rw [← ht]
        exact conj_upper_U g⁻¹ hginv t
      exact ⟨(g⁻¹.1 0 0) ^ 2 * t, by simpa [mul_assoc] using h1.symm⟩

private lemma card_normalizer_P0 : Nat.card (Subgroup.normalizer ((P0 : Subgroup G) : Set G)) = 56 := by
  let e : Subgroup.normalizer ((P0 : Subgroup G) : Set G) ≃ {a : F8 // a ≠ 0} × F8 :=
    { toFun := fun g =>
        (⟨g.1.1 0 0, by
            have hc := (mem_normalizer_P0_iff g.1).mp g.2
            have hd := det_eq g.1
            rw [hc, mul_zero, add_zero] at hd
            exact left_ne_zero_of_mul_eq_one hd⟩,
          g.1.1 0 1)
      invFun := fun ⟨⟨a, ha⟩, b⟩ =>
        ⟨mkSL a b 0 a⁻¹ (by simp [mul_inv_cancel₀ ha]),
          (mem_normalizer_P0_iff _).mpr rfl⟩
      left_inv := fun ⟨g, hg⟩ => by
        have hc := (mem_normalizer_P0_iff g).mp hg
        have hd := det_eq g
        rw [hc, mul_zero, add_zero] at hd
        have hd_eq : g.1 1 1 = (g.1 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hd
        apply Subtype.ext
        exact G_ext rfl rfl hc.symm hd_eq.symm
      right_inv := fun ⟨⟨a, ha⟩, b⟩ => by
        apply Prod.ext
        · apply Subtype.ext; rfl
        · rfl }
  rw [Nat.card_congr e, Nat.card_prod]
  let : Fintype F8 := Fintype.ofFinite F8
  have hF8 : Fintype.card F8 = 8 := by rw [← Nat.card_eq_fintype_card, card_F8]
  have h1 : Nat.card {a : F8 // a ≠ 0} = 7 := by
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq, hF8]
  rw [h1, card_F8]

private lemma card_sylow2_G :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    Nat.card (Sylow 2 G) = 9 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmul := Subgroup.card_mul_index (Subgroup.normalizer (P0 : Set G))
  have hcard : Nat.card (Subgroup.normalizer (P0 : Set G)) = 56 := card_normalizer_P0
  rw [hcard, card_G, ← Sylow.card_eq_index_normalizer P0] at hmul
  omega

private lemma card_normalizer_sylow2 (P : Sylow 2 G) :
    Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)) = 56 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmul := Subgroup.card_mul_index (Subgroup.normalizer (P : Set G))
  rw [card_G, ← Sylow.card_eq_index_normalizer P, card_sylow2_G] at hmul
  change Nat.card (Subgroup.normalizer (P : Set G)) = 56
  omega

private lemma mem_sylow_smul_iff {p : ℕ} (g : G) (P : Sylow p G) (x : G) :
    x ∈ ((g • P : Sylow p G) : Subgroup G) ↔ ∃ w ∈ (P : Subgroup G), g * w * g⁻¹ = x := by
  change x ∈ ((g • P : Sylow p G) : Set G) ↔ _
  rw [Sylow.coe_smul]
  exact Set.mem_smul_set

private lemma sylow2_inter_normalizer_eq_bot {P Q : Sylow 2 G} (hPQ : P ≠ Q) :
    ∀ x : G, x ∈ (P : Subgroup G) → x ∈ Subgroup.normalizer ((Q : Subgroup G) : Set G) → x = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P0 Q
  obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq G P0 P
  intro x hxP hxNQ
  let y := g⁻¹ * x * g
  have hyN : y ∈ Subgroup.normalizer ((P0 : Subgroup G) : Set G) := by
    rw [Subgroup.mem_normalizer_iff] at hxNQ ⊢
    intro z
    have hgz : ∀ u : G,
        g * u * g⁻¹ ∈ ((g • P0 : Sylow 2 G) : Subgroup G) ↔ u ∈ (P0 : Subgroup G) := by
      intro u
      rw [mem_sylow_smul_iff]
      exact ⟨fun ⟨w, hw, hwg⟩ => by
          have : w = u := by
            have := congrArg (fun a => g⁻¹ * a * g) hwg
            simpa [mul_assoc] using this
          exact this ▸ hw,
        fun hu => ⟨u, hu, rfl⟩⟩
    have h1 : g * z * g⁻¹ ∈ ((g • P0 : Sylow 2 G) : Subgroup G) ↔
        x * (g * z * g⁻¹) * x⁻¹ ∈ ((g • P0 : Sylow 2 G) : Subgroup G) := hxNQ (g * z * g⁻¹)
    have heq : g * (y * z * y⁻¹) * g⁻¹ = x * (g * z * g⁻¹) * x⁻¹ := by
      simp [y, mul_assoc]
    rw [← hgz z, h1, ← heq, hgz (y * z * y⁻¹)]
  have hy_sq : y * y = 1 := by
    rcases (mem_sylow_smul_iff h P0 x).mp hxP with ⟨w, hw, rfl⟩
    rcases hw with ⟨t, rfl⟩
    have hUt2 : U t * U t = 1 := by rw [U_mul, f8_add_self, U_zero]
    have hx2 : (h * U t * h⁻¹) * (h * U t * h⁻¹) = 1 := by
      calc (h * U t * h⁻¹) * (h * U t * h⁻¹) = h * (U t * U t) * h⁻¹ := by group
        _ = 1 := by rw [hUt2]; group
    calc y * y = g⁻¹ * ((h * U t * h⁻¹) * (h * U t * h⁻¹)) * g := by simp [y, mul_assoc]
      _ = 1 := by rw [hx2]; group
  have hy_upper : y.1 1 0 = 0 := (mem_normalizer_P0_iff y).mp hyN
  have hy00 : y.1 0 0 = 1 := by
    have h2 : (y * y).1 0 0 = 1 := by rw [hy_sq]; rfl
    rw [mul_entry, hy_upper, mul_zero, add_zero, ← pow_two] at h2
    exact f8_sq_eq_one h2
  have hy11 : y.1 1 1 = 1 := by
    have hd := det_eq y
    rw [hy00, hy_upper, one_mul, mul_zero, add_zero] at hd
    exact hd
  have hyU : y = U (y.1 0 1) := G_ext hy00 rfl hy_upper hy11
  by_contra hx1
  have hy1 : y ≠ 1 := by
    intro h0
    apply hx1
    calc x = g * y * g⁻¹ := by simp [y, mul_assoc]
      _ = 1 := by rw [h0, mul_one, mul_inv_cancel]
  have ht0 : y.1 0 1 ≠ 0 := fun ht => hy1 (by rw [hyU, ht, U_zero])
  rcases (mem_sylow_smul_iff h P0 x).mp hxP with ⟨w, hw, hwx⟩
  rcases hw with ⟨s, rfl⟩
  let k := h⁻¹ * g
  have hk_conj : k * U (y.1 0 1) * k⁻¹ = U s := by
    have : g * U (y.1 0 1) * g⁻¹ = h * U s * h⁻¹ := by
      rw [← hyU]
      simpa [y, mul_assoc] using hwx.symm
    calc k * U (y.1 0 1) * k⁻¹
        = h⁻¹ * (g * U (y.1 0 1) * g⁻¹) * h := by simp [k, mul_assoc]
      _ = h⁻¹ * (h * U s * h⁻¹) * h := by rw [this]
      _ = U s := by group
  have hk10 : k.1 1 0 = 0 := by
    have h10 := congrArg (fun a : G => a.1 1 0) hk_conj
    have hcalc : (k * U (y.1 0 1) * k⁻¹).1 1 0 = (k.1 1 0) ^ 2 * y.1 0 1 := by
      simp only [mul_entry, inv_00, inv_01, inv_10, inv_11, U_00, U_01, U_10, U_11,
        mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
      calc k.1 1 0 * k.1 1 1 + (k.1 1 0 * y.1 0 1 + k.1 1 1) * k.1 1 0
          = (k.1 1 0) ^ 2 * y.1 0 1 + 2 * (k.1 1 0 * k.1 1 1) := by ring
        _ = (k.1 1 0) ^ 2 * y.1 0 1 := by rw [f8_two, zero_mul, add_zero]
    rw [h10, U_10] at hcalc
    have hsq : (k.1 1 0) ^ 2 = 0 := (mul_eq_zero.mp hcalc.symm).resolve_right ht0
    exact eq_zero_of_pow_eq_zero hsq
  have hkN : k ∈ Subgroup.normalizer ((P0 : Subgroup G) : Set G) := (mem_normalizer_P0_iff k).mpr hk10
  have hksmul : k • P0 = P0 := Sylow.smul_eq_iff_mem_normalizer.mpr hkN
  apply hPQ
  calc h • P0 = h • (k • P0) := by rw [hksmul]
    _ = (h * k) • P0 := (mul_smul h k P0).symm
    _ = g • P0 := by simp [k, mul_assoc]

/-! ### Sylow 7-subgroup `T₀` and its normalizer -/

private def T0Sub : Subgroup G where
  carrier := {g | g.1 0 1 = 0 ∧ g.1 1 0 = 0}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' := by
    intro a b ⟨ha01, ha10⟩ ⟨hb01, hb10⟩
    exact ⟨by rw [mul_entry, ha01, hb01]; simp, by rw [mul_entry, ha10, hb10]; simp⟩
  inv_mem' := by
    intro a ⟨ha01, ha10⟩
    exact ⟨by rw [inv_01]; exact ha01, by rw [inv_10]; exact ha10⟩

private lemma card_T0Sub : Nat.card T0Sub = 7 := by
  classical
  let e : T0Sub ≃ {a : F8 // a ≠ 0} :=
    { toFun := fun g =>
        ⟨g.1.1 0 0, by
          have hd := det_eq g.1
          rw [g.2.1, zero_mul, add_zero] at hd
          exact left_ne_zero_of_mul_eq_one hd⟩
      invFun := fun ⟨a, ha⟩ => ⟨D a ha, ⟨rfl, rfl⟩⟩
      left_inv := fun ⟨g, h01, h10⟩ => by
        have hd := det_eq g
        rw [h01, zero_mul, add_zero] at hd
        have hd_eq : g.1 1 1 = (g.1 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hd
        apply Subtype.ext
        exact G_ext rfl h01.symm h10.symm hd_eq.symm
      right_inv := fun ⟨a, ha⟩ => by apply Subtype.ext; rfl }
  rw [Nat.card_congr e]
  let : Fintype F8 := Fintype.ofFinite F8
  have hF8 : Fintype.card F8 = 8 := by rw [← Nat.card_eq_fintype_card, card_F8]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq, hF8]

private def T0 : Sylow 7 G :=
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  Sylow.ofCard T0Sub (by rw [card_T0Sub, card_G, fac_504_7]; norm_num)

private lemma mem_normalizer_T0_iff (g : G) :
    g ∈ Subgroup.normalizer ((T0 : Subgroup G) : Set G) ↔
      (g.1 0 1 = 0 ∧ g.1 1 0 = 0) ∨ (g.1 0 0 = 0 ∧ g.1 1 1 = 0) := by
  constructor
  · intro hg
    obtain ⟨u, hu0, hu1⟩ := f8_exists_ne_zero_one
    have hDu : D u hu0 ∈ T0Sub := ⟨rfl, rfl⟩
    have hconj : g * D u hu0 * g⁻¹ ∈ T0Sub :=
      (Subgroup.mem_normalizer_iff.mp hg (D u hu0)).mp hDu
    have hu_diff : u + u⁻¹ ≠ 0 := by
      intro h0
      have hsq : u ^ 2 = 1 := by
        have hmul := congrArg (· * u) h0
        rw [add_mul, inv_mul_cancel₀ hu0, zero_mul] at hmul
        calc u ^ 2 = (u * u + 1) + 1 := by rw [add_assoc, f8_add_self, add_zero, pow_two]
          _ = 1 := by rw [hmul, zero_add]
      exact hu1 (f8_sq_eq_one hsq)
    have h01 : (g * D u hu0 * g⁻¹).1 0 1 = 0 := hconj.1
    have h10 : (g * D u hu0 * g⁻¹).1 1 0 = 0 := hconj.2
    have hab : g.1 0 0 * g.1 0 1 = 0 := by
      simp only [mul_entry, inv_00, inv_01, inv_10, inv_11, D_00, D_01, D_10, D_11,
        mul_zero, zero_mul, add_zero, zero_add] at h01
      have hfac : g.1 0 0 * g.1 0 1 * (u + u⁻¹) = 0 := by
        calc g.1 0 0 * g.1 0 1 * (u + u⁻¹)
            = g.1 0 0 * u * g.1 0 1 + g.1 0 1 * u⁻¹ * g.1 0 0 := by ring
          _ = 0 := h01
      exact (mul_eq_zero.mp hfac).resolve_right hu_diff
    have hcd : g.1 1 0 * g.1 1 1 = 0 := by
      simp only [mul_entry, inv_00, inv_01, inv_10, inv_11, D_00, D_01, D_10, D_11,
        mul_zero, zero_mul, add_zero, zero_add] at h10
      have hfac : g.1 1 0 * g.1 1 1 * (u + u⁻¹) = 0 := by
        calc g.1 1 0 * g.1 1 1 * (u + u⁻¹)
            = g.1 1 0 * u * g.1 1 1 + g.1 1 1 * u⁻¹ * g.1 1 0 := by ring
          _ = 0 := h10
      exact (mul_eq_zero.mp hfac).resolve_right hu_diff
    have hd := det_eq g
    rcases mul_eq_zero.mp hab with ha | hb
    · rw [ha, zero_mul, zero_add] at hd
      have hc0 : g.1 1 0 ≠ 0 := right_ne_zero_of_mul_eq_one hd
      exact Or.inr ⟨ha, (mul_eq_zero.mp hcd).resolve_left hc0⟩
    · rw [hb, zero_mul, add_zero] at hd
      have hd0 : g.1 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hd
      exact Or.inl ⟨hb, (mul_eq_zero.mp hcd).resolve_right hd0⟩
  · intro h
    have hconj : ∀ y : G,
        ((y.1 0 1 = 0 ∧ y.1 1 0 = 0) ∨ (y.1 0 0 = 0 ∧ y.1 1 1 = 0)) →
        ∀ z ∈ T0Sub, y * z * y⁻¹ ∈ T0Sub := by
      rintro y (⟨h01, h10⟩ | ⟨h00, h11⟩) z ⟨hz01, hz10⟩
      · constructor <;>
          simp [mul_entry, inv_00, inv_01, inv_10, inv_11, h01, h10, hz01, hz10]
      · constructor <;>
          simp [mul_entry, inv_00, inv_01, inv_10, inv_11, h00, h11, hz01, hz10]
    have hinv : (g⁻¹.1 0 1 = 0 ∧ g⁻¹.1 1 0 = 0) ∨ (g⁻¹.1 0 0 = 0 ∧ g⁻¹.1 1 1 = 0) := by
      rcases h with ⟨h01, h10⟩ | ⟨h00, h11⟩
      · exact Or.inl ⟨by rw [inv_01]; exact h01, by rw [inv_10]; exact h10⟩
      · exact Or.inr ⟨by rw [inv_00]; exact h11, by rw [inv_11]; exact h00⟩
    rw [Subgroup.mem_normalizer_iff]
    intro x
    constructor
    · intro hx; exact hconj g h x hx
    · intro hx
      have h1 : g⁻¹ * (g * x * g⁻¹) * (g⁻¹)⁻¹ ∈ T0Sub := hconj g⁻¹ hinv (g * x * g⁻¹) hx
      have h2 : g⁻¹ * (g * x * g⁻¹) * (g⁻¹)⁻¹ = x := by group
      rw [h2] at h1
      exact h1

private lemma card_normalizer_T0 :
    Nat.card (Subgroup.normalizer ((T0 : Subgroup G) : Set G)) = 14 := by
  classical
  let e : Subgroup.normalizer ((T0 : Subgroup G) : Set G) ≃ Bool × {a : F8 // a ≠ 0} :=
    { toFun := fun ⟨g, hg⟩ =>
        if h0 : g.1 0 0 ≠ 0 then
          (false, ⟨g.1 0 0, h0⟩)
        else
          (true, ⟨g.1 0 1, by
            have hd := det_eq g
            rw [not_not.mp h0, zero_mul, zero_add] at hd
            exact left_ne_zero_of_mul_eq_one hd⟩)
      invFun := fun
        | (false, ⟨a, ha⟩) =>
            ⟨D a ha, (mem_normalizer_T0_iff _).mpr (Or.inl ⟨rfl, rfl⟩)⟩
        | (true, ⟨b, hb⟩) =>
            ⟨mkSL 0 b b⁻¹ 0 (by simp [mul_inv_cancel₀ hb]),
              (mem_normalizer_T0_iff _).mpr (Or.inr ⟨rfl, rfl⟩)⟩
      left_inv := fun ⟨g, hg⟩ => by
        rcases (mem_normalizer_T0_iff g).mp hg with ⟨h01, h10⟩ | ⟨h00, h11⟩
        · have hd := det_eq g
          rw [h01, zero_mul, add_zero] at hd
          have ha0 : g.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hd
          have hd_eq : g.1 1 1 = (g.1 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hd
          simp only [ha0, ne_eq, not_false_eq_true, ↓reduceDIte]
          apply Subtype.ext
          exact G_ext rfl h01.symm h10.symm hd_eq.symm
        · have hd := det_eq g
          rw [h00, zero_mul, zero_add] at hd
          have hc_eq : g.1 1 0 = (g.1 0 1)⁻¹ := eq_inv_of_mul_eq_one_right hd
          simp only [h00, ne_eq, not_true_eq_false, ↓reduceDIte]
          apply Subtype.ext
          exact G_ext h00.symm rfl hc_eq.symm h11.symm
      right_inv := fun
        | (false, ⟨a, ha⟩) => by
            dsimp only
            rw [dif_pos (by rw [D_00]; exact ha)]
            apply Prod.ext rfl (Subtype.ext (D_00 a ha))
        | (true, ⟨b, hb⟩) => by
            dsimp only
            rw [dif_neg (by rw [mkSL_00]; exact not_not.mpr rfl)]
            apply Prod.ext rfl (Subtype.ext rfl) }
  rw [Nat.card_congr e, Nat.card_prod]
  let : Fintype F8 := Fintype.ofFinite F8
  have hF8 : Fintype.card F8 = 8 := by rw [← Nat.card_eq_fintype_card, card_F8]
  have h1 : Nat.card {a : F8 // a ≠ 0} = 7 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq, hF8]
  rw [Nat.card_eq_fintype_card, Fintype.card_bool, h1]

private lemma card_sylow7_G :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    Nat.card (Sylow 7 G) = 36 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hmul := Subgroup.card_mul_index (Subgroup.normalizer (T0 : Set G))
  have hcard : Nat.card (Subgroup.normalizer (T0 : Set G)) = 14 := card_normalizer_T0
  rw [hcard, card_G, ← Sylow.card_eq_index_normalizer T0] at hmul
  omega

private lemma card_normalizer_sylow7 (Q : Sylow 7 G) :
    Nat.card (Subgroup.normalizer ((Q : Subgroup G) : Set G)) = 14 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hmul := Subgroup.card_mul_index (Subgroup.normalizer (Q : Set G))
  rw [card_G, ← Sylow.card_eq_index_normalizer Q, card_sylow7_G] at hmul
  change Nat.card (Subgroup.normalizer (Q : Set G)) = 14
  omega

/-! ### General Sylow and free-action helpers -/

private lemma free_action_card_dvd {P X : Type*} [Group P] [Finite P] [Finite X] [MulAction P X]
    (hfree : ∀ (g : P) (x : X), g • x = x → g = 1) :
    Nat.card P ∣ Nat.card X := by
  classical
  let Q := MulAction.orbitRel.Quotient P X
  let rep : Q → X := Quotient.out
  let f : P × Q → X := fun p => p.1 • rep p.2
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨g₁, q₁⟩ ⟨g₂, q₂⟩ heq
      dsimp only [f] at heq
      have hq : q₁ = q₂ := by
        have h1 : (⟦rep q₁⟧ : Q) = q₁ := Quotient.out_eq q₁
        have h2 : (⟦rep q₂⟧ : Q) = q₂ := Quotient.out_eq q₂
        have hr1 : (⟦g₁ • rep q₁⟧ : Q) = ⟦rep q₁⟧ := Quotient.sound ⟨g₁, rfl⟩
        have hr2 : (⟦g₂ • rep q₂⟧ : Q) = ⟦rep q₂⟧ := Quotient.sound ⟨g₂, rfl⟩
        calc q₁ = ⟦rep q₁⟧ := h1.symm
          _ = ⟦g₁ • rep q₁⟧ := hr1.symm
          _ = ⟦g₂ • rep q₂⟧ := congrArg (Quotient.mk _) heq
          _ = ⟦rep q₂⟧ := hr2
          _ = q₂ := h2
      subst hq
      have hg : (g₂⁻¹ * g₁) • rep q₁ = rep q₁ := by
        rw [mul_smul, heq, inv_smul_smul]
      have h1 : g₂⁻¹ * g₁ = 1 := hfree _ _ hg
      have hg12 : g₁ = g₂ := (inv_mul_eq_one.mp h1).symm
      exact Prod.ext hg12 rfl
    · intro x
      let q : Q := ⟦x⟧
      have hrel : MulAction.orbitRel P X x (rep q) := Quotient.exact (Quotient.out_eq q).symm
      rcases hrel with ⟨g, hg⟩
      exact ⟨(g, q), hg⟩
  have he : Nat.card (P × Q) = Nat.card X := Nat.card_congr (Equiv.ofBijective f hbij)
  rw [Nat.card_prod] at he
  exact ⟨Nat.card Q, he.symm⟩

private lemma iSup_sylow_eq_top {p : ℕ} [Fact p.Prime]
    (hnonbot : ∃ P : Sylow p G, (P : Subgroup G) ≠ ⊥) :
    (⨆ P : Sylow p G, (P : Subgroup G)) = ⊤ := by
  have : IsSimpleGroup G := isSimple_G
  set K : Subgroup G := ⨆ P : Sylow p G, (P : Subgroup G)
  have hKnorm : K.Normal := by
    refine ⟨fun n hn g => ?_⟩
    have hle : K ≤ K.comap (MulAut.conj g).toMonoidHom := by
      refine iSup_le fun P => ?_
      intro x hx
      show g * x * g⁻¹ ∈ K
      have hmem : g * x * g⁻¹ ∈ ((g • P : Sylow p G) : Subgroup G) :=
        (mem_sylow_smul_iff g P _).mpr ⟨x, hx, rfl⟩
      exact le_iSup (fun Q : Sylow p G => (Q : Subgroup G)) (g • P) hmem
    exact hle hn
  rcases hnonbot with ⟨P, hP⟩
  have hKbot : K ≠ ⊥ := by
    intro h0
    apply hP
    exact le_bot_iff.mp (h0 ▸ le_iSup (fun Q : Sylow p G => (Q : Subgroup G)) P)
  exact (IsSimpleGroup.eq_bot_or_eq_top_of_normal K hKnorm).resolve_left hKbot

private lemma eq_top_of_sylow_le {p : ℕ} [Fact p.Prime] {H : Subgroup G}
    (hcard_dvd : p ^ (Nat.card G).factorization p ∣ Nat.card H)
    (hcard_eq : Nat.card (Sylow p H) = Nat.card (Sylow p G))
    (hnonbot : ∃ P : Sylow p G, (P : Subgroup G) ≠ ⊥) :
    H = ⊤ := by
  have hfac : (Nat.card H).factorization p = (Nat.card G).factorization p := by
    have hH0 : Nat.card H ≠ 0 := Nat.card_pos.ne'
    have hG0 : Nat.card G ≠ 0 := Nat.card_pos.ne'
    have hle : (Nat.card H).factorization p ≤ (Nat.card G).factorization p :=
      (Nat.factorization_le_iff_dvd hH0 hG0).mpr (Subgroup.card_subgroup_dvd_card H) p
    have hge : (Nat.card G).factorization p ≤ (Nat.card H).factorization p :=
      (Nat.Prime.pow_dvd_iff_le_factorization Fact.out hH0).mp hcard_dvd
    exact le_antisymm hle hge
  let emb : Sylow p H → Sylow p G := fun P =>
    Sylow.ofCard ((P : Subgroup H).map H.subtype) (by
      rw [Nat.card_congr (Subgroup.equivMapOfInjective (P : Subgroup H) H.subtype
          H.subtype_injective).toEquiv.symm,
        P.card_eq_multiplicity, hfac])
  have hemb_inj : Function.Injective emb := by
    intro P Q hPQ
    have hmap : ((P : Subgroup H).map H.subtype : Subgroup G) =
        ((Q : Subgroup H).map H.subtype : Subgroup G) :=
      congrArg (fun S : Sylow p G => (S : Subgroup G)) hPQ
    apply Sylow.ext
    ext x
    constructor
    · intro hx
      have hx' : (x : G) ∈ (Q : Subgroup H).map H.subtype := hmap ▸ ⟨x, hx, rfl⟩
      rcases hx' with ⟨y, hy, hyx⟩
      exact (Subtype.ext hyx) ▸ hy
    · intro hx
      have hx' : (x : G) ∈ (P : Subgroup H).map H.subtype := hmap.symm ▸ ⟨x, hx, rfl⟩
      rcases hx' with ⟨y, hy, hyx⟩
      exact (Subtype.ext hyx) ▸ hy
  have hemb_bij : Function.Bijective emb := by
    let : Fintype (Sylow p H) := Fintype.ofFinite _
    let : Fintype (Sylow p G) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard_eq
    exact (Fintype.bijective_iff_injective_and_card emb).mpr ⟨hemb_inj, hcard_eq⟩
  have hall : ∀ Q : Sylow p G, (Q : Subgroup G) ≤ H := by
    intro Q
    obtain ⟨P, rfl⟩ := hemb_bij.2 Q
    rintro x ⟨y, _, rfl⟩
    exact y.2
  rw [eq_top_iff, ← iSup_sylow_eq_top hnonbot]
  exact iSup_le hall

private lemma card_normalizer_H_dvd {p : ℕ} [Fact p.Prime] {H : Subgroup G}
    (hcard_dvd : p ^ (Nat.card G).factorization p ∣ Nat.card H)
    (P : Sylow p H) :
    let hfac : (Nat.card H).factorization p = (Nat.card G).factorization p := by
      have hH0 : Nat.card H ≠ 0 := Nat.card_pos.ne'
      have hG0 : Nat.card G ≠ 0 := Nat.card_pos.ne'
      exact le_antisymm
        ((Nat.factorization_le_iff_dvd hH0 hG0).mpr (Subgroup.card_subgroup_dvd_card H) p)
        ((Nat.Prime.pow_dvd_iff_le_factorization Fact.out hH0).mp hcard_dvd)
    let PG : Sylow p G := Sylow.ofCard ((P : Subgroup H).map H.subtype) (by
      rw [Nat.card_congr (Subgroup.equivMapOfInjective (P : Subgroup H) H.subtype
          H.subtype_injective).toEquiv.symm,
        P.card_eq_multiplicity, hfac])
    Nat.card (Subgroup.normalizer ((P : Subgroup H) : Set H)) ∣
      Nat.card (Subgroup.normalizer ((PG : Subgroup G) : Set G)) := by
  intro hfac PG
  have hle : (Subgroup.normalizer ((P : Subgroup H) : Set H)).map H.subtype ≤
      Subgroup.normalizer ((PG : Subgroup G) : Set G) := by
    rintro _ ⟨h, hh, rfl⟩
    change h ∈ Subgroup.normalizer ((P : Subgroup H) : Set H) at hh
    rw [Subgroup.mem_normalizer_iff] at hh ⊢
    intro x
    show x ∈ (P : Subgroup H).map H.subtype ↔
      (h : G) * x * (h : G)⁻¹ ∈ (P : Subgroup H).map H.subtype
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨h * y * h⁻¹, (hh y).mp hy, by simp⟩
    · rintro ⟨y, hy, hyx⟩
      have hxH : x = ((h⁻¹ * y * h : H) : G) := by
        apply_fun (fun z => (h : G)⁻¹ * z * (h : G)) at hyx
        simpa [mul_assoc] using hyx.symm
      rw [hxH]
      have hy' : h * (h⁻¹ * y * h) * h⁻¹ ∈ (P : Subgroup H) := by
        have hEq : h * (h⁻¹ * y * h) * h⁻¹ = y := by group
        rw [hEq]
        exact hy
      exact ⟨h⁻¹ * y * h, (hh (h⁻¹ * y * h)).mpr hy', rfl⟩
  have hcard_eq : Nat.card (Subgroup.normalizer ((P : Subgroup H) : Set H)) =
      Nat.card ((Subgroup.normalizer ((P : Subgroup H) : Set H)).map H.subtype) :=
    Nat.card_congr (Subgroup.equivMapOfInjective _ H.subtype H.subtype_injective).toEquiv
  rw [hcard_eq]
  exact Subgroup.card_dvd_of_le hle

private lemma eq_top_of_dvd_24 {H : Subgroup G} (h24 : 24 ∣ Nat.card H) : H = ⊤ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h8 : 2 ^ (Nat.card G).factorization 2 ∣ Nat.card H := by
    rw [card_G, fac_504_2]
    exact dvd_trans (by decide : 2 ^ 3 ∣ 24) h24
  have h3 : 3 ∣ Nat.card H := dvd_trans (by decide : 3 ∣ 24) h24
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 H))
  have hnorm_dvd := card_normalizer_H_dvd h8 P
  dsimp only at hnorm_dvd
  rw [card_normalizer_sylow2] at hnorm_dvd
  have hmul :
      Nat.card (Subgroup.normalizer ((P : Subgroup H) : Set H)) * Nat.card (Sylow 2 H) =
        Nat.card H := by
    change Nat.card (Subgroup.normalizer (P : Set H)) * Nat.card (Sylow 2 H) = Nat.card H
    rw [Sylow.card_eq_index_normalizer P, Subgroup.card_mul_index]
  have h3_n2 : 3 ∣ Nat.card (Sylow 2 H) := by
    have hcop : Nat.Coprime 3 (Nat.card (Subgroup.normalizer ((P : Subgroup H) : Set H))) :=
      Nat.Coprime.coprime_dvd_right hnorm_dvd (by decide : Nat.Coprime 3 56)
    exact hcop.dvd_of_dvd_mul_left (hmul.symm ▸ h3)
  have hfac : (Nat.card H).factorization 2 = (Nat.card G).factorization 2 := by
    have hH0 : Nat.card H ≠ 0 := Nat.card_pos.ne'
    have hG0 : Nat.card G ≠ 0 := Nat.card_pos.ne'
    exact le_antisymm
      ((Nat.factorization_le_iff_dvd hH0 hG0).mpr (Subgroup.card_subgroup_dvd_card H) 2)
      ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hH0).mp h8)
  let emb : Sylow 2 H → Sylow 2 G := fun Q =>
    Sylow.ofCard ((Q : Subgroup H).map H.subtype) (by
      rw [Nat.card_congr (Subgroup.equivMapOfInjective (Q : Subgroup H) H.subtype
          H.subtype_injective).toEquiv.symm,
        Q.card_eq_multiplicity, hfac])
  have hemb_inj : Function.Injective emb := by
    intro Q₁ Q₂ hQ
    have hmap : ((Q₁ : Subgroup H).map H.subtype : Subgroup G) =
        ((Q₂ : Subgroup H).map H.subtype : Subgroup G) :=
      congrArg (fun S : Sylow 2 G => (S : Subgroup G)) hQ
    apply Sylow.ext; ext x
    constructor
    · intro hx
      have hx' : (x : G) ∈ (Q₂ : Subgroup H).map H.subtype := hmap ▸ ⟨x, hx, rfl⟩
      rcases hx' with ⟨y, hy, hyx⟩
      exact (Subtype.ext hyx) ▸ hy
    · intro hx
      have hx' : (x : G) ∈ (Q₁ : Subgroup H).map H.subtype := hmap.symm ▸ ⟨x, hx, rfl⟩
      rcases hx' with ⟨y, hy, hyx⟩
      exact (Subtype.ext hyx) ▸ hy
  have hn2_le : Nat.card (Sylow 2 H) ≤ 9 := by
    rw [← card_sylow2_G]
    exact Nat.card_le_card_of_injective emb hemb_inj
  let X := {Q : Sylow 2 H // Q ≠ P}
  let : MulAction P X :=
    { smul := fun g ⟨Q, hQ⟩ =>
        ⟨(g : H) • Q, fun heq => by
          apply hQ
          have hP : (g : H) • P = P :=
            Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer g.2)
          have := congrArg ((g : H)⁻¹ • ·) (heq.trans hP.symm)
          simpa using this⟩
      one_smul := fun ⟨Q, hQ⟩ => Subtype.ext (one_smul H Q)
      mul_smul := fun g₁ g₂ ⟨Q, hQ⟩ => Subtype.ext (mul_smul (g₁ : H) (g₂ : H) Q) }
  have hfree : ∀ (g : P) (x : X), g • x = x → g = 1 := by
    rintro g ⟨Q, hQ⟩ hg
    have hsmul : (g : H) • Q = Q := congrArg Subtype.val hg
    have hgNQ : (g : H) ∈ Subgroup.normalizer ((Q : Subgroup H) : Set H) :=
      Sylow.smul_eq_iff_mem_normalizer.mp hsmul
    have hmemP : ((g : H) : G) ∈ (emb P : Subgroup G) := ⟨(g : H), g.2, rfl⟩
    have hmemNQ : ((g : H) : G) ∈ Subgroup.normalizer ((emb Q : Subgroup G) : Set G) := by
      rw [Subgroup.mem_normalizer_iff] at hgNQ ⊢
      intro z
      show z ∈ (Q : Subgroup H).map H.subtype ↔
        ((g : H) : G) * z * ((g : H) : G)⁻¹ ∈ (Q : Subgroup H).map H.subtype
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨(g : H) * y * (g : H)⁻¹, (hgNQ y).mp hy, by simp⟩
      · rintro ⟨y, hy, hyz⟩
        have hz : z = (((g : H)⁻¹ * y * (g : H) : H) : G) := by
          apply_fun (fun w => ((g : H) : G)⁻¹ * w * ((g : H) : G)) at hyz
          simpa [mul_assoc] using hyz.symm
        rw [hz]
        have hy' : (g : H) * ((g : H)⁻¹ * y * (g : H)) * (g : H)⁻¹ ∈ (Q : Subgroup H) := by
          have hEq : (g : H) * ((g : H)⁻¹ * y * (g : H)) * (g : H)⁻¹ = y := by group
          rw [hEq]
          exact hy
        exact ⟨(g : H)⁻¹ * y * (g : H), (hgNQ _).mpr hy', rfl⟩
    have hne : emb P ≠ emb Q := fun h => hQ (hemb_inj h).symm
    have hg1 : ((g : H) : G) = 1 := sylow2_inter_normalizer_eq_bot hne _ hmemP hmemNQ
    exact Subtype.ext (Subtype.ext hg1)
  have h8_dvd_X : 8 ∣ Nat.card X := by
    have hPcard : Nat.card P = 8 := by
      rw [P.card_eq_multiplicity, hfac, card_G, fac_504_2]; norm_num
    rw [← hPcard]
    exact free_action_card_dvd hfree
  have hcard_X : Nat.card X = Nat.card (Sylow 2 H) - 1 := by
    classical
    let : Fintype (Sylow 2 H) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    simp [X, Fintype.card_subtype_compl]
  have hn2_pos : 0 < Nat.card (Sylow 2 H) := Nat.card_pos
  have hn2_eq9 : Nat.card (Sylow 2 H) = 9 := by
    rw [hcard_X] at h8_dvd_X
    rcases h3_n2 with ⟨k, hk⟩
    rcases h8_dvd_X with ⟨m, hm⟩
    omega
  exact eq_top_of_sylow_le h8 (hn2_eq9.trans card_sylow2_G.symm)
    ⟨P0, fun h0 => by
      have hcard := card_P0Sub
      have h1 : Nat.card (P0 : Subgroup G) = 1 := by rw [h0]; exact Nat.card_unique
      change Nat.card P0Sub = 1 at h1
      omega⟩

private lemma eq_top_of_dvd_21 {H : Subgroup G} (h21 : 21 ∣ Nat.card H) : H = ⊤ := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h7 : 7 ^ (Nat.card G).factorization 7 ∣ Nat.card H := by
    rw [card_G, fac_504_7, pow_one]
    exact dvd_trans (by decide : 7 ∣ 21) h21
  have h3 : 3 ∣ Nat.card H := dvd_trans (by decide : 3 ∣ 21) h21
  obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow 7 H))
  have hnorm_dvd := card_normalizer_H_dvd h7 Q
  dsimp only at hnorm_dvd
  rw [card_normalizer_sylow7] at hnorm_dvd
  have hmul :
      Nat.card (Subgroup.normalizer ((Q : Subgroup H) : Set H)) * Nat.card (Sylow 7 H) =
        Nat.card H := by
    change Nat.card (Subgroup.normalizer (Q : Set H)) * Nat.card (Sylow 7 H) = Nat.card H
    rw [Sylow.card_eq_index_normalizer Q, Subgroup.card_mul_index]
  have h3_n7 : 3 ∣ Nat.card (Sylow 7 H) := by
    have hcop : Nat.Coprime 3 (Nat.card (Subgroup.normalizer ((Q : Subgroup H) : Set H))) :=
      Nat.Coprime.coprime_dvd_right hnorm_dvd (by decide : Nat.Coprime 3 14)
    exact hcop.dvd_of_dvd_mul_left (hmul.symm ▸ h3)
  have hfac : (Nat.card H).factorization 7 = (Nat.card G).factorization 7 := by
    have hH0 : Nat.card H ≠ 0 := Nat.card_pos.ne'
    have hG0 : Nat.card G ≠ 0 := Nat.card_pos.ne'
    exact le_antisymm
      ((Nat.factorization_le_iff_dvd hH0 hG0).mpr (Subgroup.card_subgroup_dvd_card H) 7)
      ((Nat.Prime.pow_dvd_iff_le_factorization Fact.out hH0).mp h7)
  have h7_dvd_N : 7 ∣ Nat.card (Subgroup.normalizer ((Q : Subgroup H) : Set H)) := by
    have hQcard : Nat.card (Q : Subgroup H) = 7 := by
      rw [Q.card_eq_multiplicity, hfac, card_G, fac_504_7, pow_one]
    have hdvd : Nat.card (Q : Subgroup H) ∣
        Nat.card (Subgroup.normalizer ((Q : Subgroup H) : Set H)) :=
      Subgroup.card_dvd_of_le Subgroup.le_normalizer
    rw [hQcard] at hdvd
    exact hdvd
  have hn7_dvd72 : Nat.card (Sylow 7 H) ∣ 72 := by
    have hH_dvd : Nat.card H ∣ 504 := card_G ▸ Subgroup.card_subgroup_dvd_card H
    have h7mul : 7 * Nat.card (Sylow 7 H) ∣ 504 :=
      dvd_trans (mul_dvd_mul_right h7_dvd_N _) (hmul ▸ hH_dvd)
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 7)).mp (by simpa using h7mul)
  have hn7_mod : Nat.card (Sylow 7 H) ≡ 1 [MOD 7] := card_sylow_modEq_one 7 H
  let emb : Sylow 7 H → Sylow 7 G := fun R =>
    Sylow.ofCard ((R : Subgroup H).map H.subtype) (by
      rw [Nat.card_congr (Subgroup.equivMapOfInjective (R : Subgroup H) H.subtype
          H.subtype_injective).toEquiv.symm,
        R.card_eq_multiplicity, hfac])
  have hemb_inj : Function.Injective emb := by
    intro R₁ R₂ hR
    have hmap : ((R₁ : Subgroup H).map H.subtype : Subgroup G) =
        ((R₂ : Subgroup H).map H.subtype : Subgroup G) :=
      congrArg (fun S : Sylow 7 G => (S : Subgroup G)) hR
    apply Sylow.ext; ext x
    constructor
    · intro hx
      have hx' : (x : G) ∈ (R₂ : Subgroup H).map H.subtype := hmap ▸ ⟨x, hx, rfl⟩
      rcases hx' with ⟨y, hy, hyx⟩
      exact (Subtype.ext hyx) ▸ hy
    · intro hx
      have hx' : (x : G) ∈ (R₁ : Subgroup H).map H.subtype := hmap.symm ▸ ⟨x, hx, rfl⟩
      rcases hx' with ⟨y, hy, hyx⟩
      exact (Subtype.ext hyx) ▸ hy
  have hn7_le : Nat.card (Sylow 7 H) ≤ 36 := by
    rw [← card_sylow7_G]
    exact Nat.card_le_card_of_injective emb hemb_inj
  have hn7_eq36 : Nat.card (Sylow 7 H) = 36 := by
    have hmod' : Nat.card (Sylow 7 H) % 7 = 1 := hn7_mod
    have h3' : Nat.card (Sylow 7 H) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3_n7
    rcases hn7_dvd72 with ⟨q, hq⟩
    have hn7_pos : 0 < Nat.card (Sylow 7 H) := Nat.card_pos
    have h15_or_36 : Nat.card (Sylow 7 H) = 15 ∨ Nat.card (Sylow 7 H) = 36 := by omega
    rcases h15_or_36 with h15 | h36
    · rw [h15] at hq; omega
    · exact h36
  exact eq_top_of_sylow_le h7 (hn7_eq36.trans card_sylow7_G.symm)
    ⟨T0, fun h0 => by
      have hcard := card_T0Sub
      have h1 : Nat.card (T0 : Subgroup G) = 1 := by rw [h0]; exact Nat.card_unique
      change Nat.card T0Sub = 1 at h1
      omega⟩

end

end OMA.P_mo_384382

open OMA.P_mo_384382 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_384382.main) := by
  intro hmain
  have : IsSimpleGroup G := isSimple_G
  have hC := hmain G
  obtain ⟨H, hHne, hdiv⟩ := hC 21 24 (by rw [card_G])
  have hmul : H.index * Nat.card H = 21 * 24 := by
    rw [Subgroup.index_mul_card, card_G]
  have hpos : 0 < H.index := by
    rcases Nat.eq_zero_or_pos H.index with h0 | hp
    · rw [h0, zero_mul] at hmul; omega
    · exact hp
  rcases hdiv with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h24 : 24 ∣ Nat.card H := by
      refine ⟨k, ?_⟩
      have : H.index * Nat.card H = H.index * (24 * k) := by
        rw [hmul, hk]; ring
      exact Nat.eq_of_mul_eq_mul_left hpos this
    exact hHne (eq_top_of_dvd_24 h24)
  · have h21 : 21 ∣ Nat.card H := by
      refine ⟨k, ?_⟩
      have : H.index * Nat.card H = H.index * (21 * k) := by
        rw [hmul, hk]; ring
      exact Nat.eq_of_mul_eq_mul_left hpos this
    exact hHne (eq_top_of_dvd_21 h21)

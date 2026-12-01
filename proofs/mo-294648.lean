import OMAStatements.S_mo_294648
import Mathlib

/-!
Disproof for MathOverflow question 294648 (statement `OMA.S_mo_294648.main`).

Idea: the Fano plane in characteristic zero.

1. Take `K = ℂ` and `L` the lattice of all subspaces of `(ZMod 2)^3`. It is finite, modular
   (a Mathlib instance), and arguesian: for submodules the Arguesian law is checked on elements.
   If `x = y₀ + z₀ = y₁ + z₁ = y₂ + z₂` with `yᵢ ∈ aᵢ`, `zᵢ ∈ bᵢ`, then
   `z₀ - z₁ = y₁ - y₀` lies in `c₂`, and `y₁ - y₀ = (y₁ - y₂) - (y₀ - y₂)` lies in `c₀ ⊔ c₁`,
   so `z₀ = (z₀ - z₁) + z₁` lies in `b₀ ⊓ (c ⊔ b₁)` and `x = y₀ + z₀` lies in the right side.
2. Let `n` be the dimension function of `L`. It is monotone, and supermodular because
   `dim (a ⊔ b) + dim (a ⊓ b) = dim a + dim b`.
3. Suppose subspaces `V a` of a complex vector space `W` realize `n`. Then `V` is monotone,
   `V ⊥ = 0`, and `V a ∩ V b = 0` whenever `a ⊓ b = ⊥`. Pick nonzero `v₁, v₂, v₃, v₇` in the
   images of the points `e₁, e₂, e₃, e₁ + e₂ + e₃`. Since the point `e₃` meets the line
   `⟨e₁, e₂⟩` in `⊥` (and `e₁` meets `e₂` in `⊥`), the vectors `v₁, v₂, v₃` are linearly
   independent, so they span the 3-dimensional space `V ⊤`, and `v₇ = a v₁ + b v₂ + c v₃`.
   Each coefficient is nonzero, since the point `e₁ + e₂ + e₃` meets each coordinate line in `⊥`.
4. Put `uᵢ = (coefficient) • vᵢ`, so `v₇ = u₁ + u₂ + u₃`. Then `u₁ + u₂` lies in the image of the
   line `⟨e₁, e₂⟩` and, being `v₇ - u₃`, in the image of the line `⟨e₃, e₁ + e₂ + e₃⟩`; the meet
   of these two lines is the point `e₁ + e₂`, so `u₁ + u₂ ∈ V ⟨e₁ + e₂⟩`. Likewise
   `u₁ + u₃ ∈ V ⟨e₁ + e₃⟩` and `u₂ + u₃ ∈ V ⟨e₂ + e₃⟩`.
5. The three points `e₁ + e₂, e₁ + e₃, e₂ + e₃` lie on one line of the Fano plane, whose image
   has dimension 2. But `u₁ + u₂, u₁ + u₃, u₂ + u₃` are linearly independent over `ℂ`
   (this uses `2 ≠ 0`), a contradiction.
The finitely many facts about subspaces of `(ZMod 2)^3` are checked by `decide`.
-/

namespace MO294648

open OMA.S_mo_294648

/-- Every submodule lattice satisfies the Arguesian law. -/
theorem submodule_isArguesian (R M : Type) [Ring R] [AddCommGroup M] [Module R M] :
    IsArguesian (Submodule R M) := by
  intro a₀ a₁ a₂ b₀ b₁ b₂ x hx
  simp only [Submodule.mem_inf] at hx
  obtain ⟨⟨h0, h1⟩, h2⟩ := hx
  rw [Submodule.mem_sup] at h0 h1 h2
  obtain ⟨y0, hy0, z0, hz0, rfl⟩ := h0
  obtain ⟨y1, hy1, z1, hz1, e1⟩ := h1
  obtain ⟨y2, hy2, z2, hz2, e2⟩ := h2
  have k01 : z0 - z1 = y1 - y0 := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm z0, e1]
  have k12 : y1 - y2 = z2 - z1 := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm z2, e2, e1]
  have k02 : y0 - y2 = z2 - z0 := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm z2, e2]
  have hc0 : y1 - y2 ∈ (a₁ ⊔ a₂) ⊓ (b₁ ⊔ b₂) := by
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · exact Submodule.sub_mem _ (Submodule.mem_sup_left hy1) (Submodule.mem_sup_right hy2)
    · rw [k12]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right hz2) (Submodule.mem_sup_left hz1)
  have hc1 : y0 - y2 ∈ (a₀ ⊔ a₂) ⊓ (b₀ ⊔ b₂) := by
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · exact Submodule.sub_mem _ (Submodule.mem_sup_left hy0) (Submodule.mem_sup_right hy2)
    · rw [k02]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right hz2) (Submodule.mem_sup_left hz0)
  have hc : z0 - z1 ∈ ((a₀ ⊔ a₁) ⊓ (b₀ ⊔ b₁)) ⊓
      (((a₁ ⊔ a₂) ⊓ (b₁ ⊔ b₂)) ⊔ ((a₀ ⊔ a₂) ⊓ (b₀ ⊔ b₂))) := by
    refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
    · rw [k01]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right hy1) (Submodule.mem_sup_left hy0)
    · exact Submodule.sub_mem _ (Submodule.mem_sup_left hz0) (Submodule.mem_sup_right hz1)
    · have : z0 - z1 = (y1 - y2) - (y0 - y2) := by rw [k01]; abel
      rw [this]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left hc0) (Submodule.mem_sup_right hc1)
  refine Submodule.mem_sup.2 ⟨y0, hy0, z0, Submodule.mem_inf.2 ⟨hz0, ?_⟩, rfl⟩
  refine Submodule.mem_sup.2 ⟨z0 - z1, hc, z1, hz1, by abel⟩

abbrev V3 := Fin 3 → ZMod 2
abbrev FL := Submodule (ZMod 2) V3

def pt (u : V3) : FL := Submodule.span (ZMod 2) {u}
def ln (u v : V3) : FL := Submodule.span (ZMod 2) (Set.range ![u, v])

lemma mem_pt (u x : V3) : x ∈ pt u ↔ ∃ a : ZMod 2, a • u = x := Submodule.mem_span_singleton

lemma mem_ln (u v x : V3) : x ∈ ln u v ↔ ∃ c : Fin 2 → ZMod 2, c 0 • u + c 1 • v = x := by
  unfold ln; rw [Submodule.mem_span_range_iff_exists_fun]; simp [Fin.sum_univ_two]

/-- The rank function of the Fano lattice. -/
noncomputable def nF (p : FL) : ℕ := Module.finrank (ZMod 2) p

lemma nF_mono : Monotone nF := fun _ _ h => Submodule.finrank_mono h

lemma nF_super (a b : FL) : nF a + nF b ≤ nF (a ⊔ b) + nF (a ⊓ b) :=
  (Submodule.finrank_sup_add_finrank_inf_eq a b).ge

lemma nF_pt (u : V3) (hu : u ≠ 0) : nF (pt u) = 1 := finrank_span_singleton hu

lemma nF_top : nF ⊤ = 3 := by
  unfold nF; rw [finrank_top]; simp

lemma nF_bot : nF ⊥ = 0 := by unfold nF; simp

lemma nF_ln (u v : V3) (h : ∀ s t : ZMod 2, s • u + t • v = 0 → s = 0 ∧ t = 0) :
    nF (ln u v) = 2 := by
  unfold nF ln
  rw [finrank_span_eq_card (LinearIndependent.pair_iff.2 h)]
  simp

-- the seven points and the seven lines of the Fano plane that we use
def p1 : FL := pt ![1,0,0]
def p2 : FL := pt ![0,1,0]
def p3 : FL := pt ![0,0,1]
def p7 : FL := pt ![1,1,1]
def p12 : FL := pt ![1,1,0]
def p13 : FL := pt ![1,0,1]
def p23 : FL := pt ![0,1,1]
def l12 : FL := ln ![1,0,0] ![0,1,0]
def l13 : FL := ln ![1,0,0] ![0,0,1]
def l23 : FL := ln ![0,1,0] ![0,0,1]
def lA : FL := ln ![1,0,0] ![1,1,1]
def lB : FL := ln ![0,1,0] ![1,1,1]
def lC : FL := ln ![0,0,1] ![1,1,1]
def lD : FL := ln ![1,1,0] ![1,0,1]

lemma f_p1p2 : p1 ⊓ p2 = ⊥ := by
  rw [eq_bot_iff]; intro x hx
  rw [p1, p2, Submodule.mem_inf, mem_pt, mem_pt] at hx; rw [Submodule.mem_bot]
  revert x hx; decide

lemma f_p3l12 : p3 ⊓ l12 = ⊥ := by
  rw [eq_bot_iff]; intro x hx
  rw [p3, l12, Submodule.mem_inf, mem_pt, mem_ln] at hx; rw [Submodule.mem_bot]
  revert x hx; decide

lemma f_p7l12 : p7 ⊓ l12 = ⊥ := by
  rw [eq_bot_iff]; intro x hx
  rw [p7, l12, Submodule.mem_inf, mem_pt, mem_ln] at hx; rw [Submodule.mem_bot]
  revert x hx; decide

lemma f_p7l13 : p7 ⊓ l13 = ⊥ := by
  rw [eq_bot_iff]; intro x hx
  rw [p7, l13, Submodule.mem_inf, mem_pt, mem_ln] at hx; rw [Submodule.mem_bot]
  revert x hx; decide

lemma f_p7l23 : p7 ⊓ l23 = ⊥ := by
  rw [eq_bot_iff]; intro x hx
  rw [p7, l23, Submodule.mem_inf, mem_pt, mem_ln] at hx; rw [Submodule.mem_bot]
  revert x hx; decide

lemma pt_le_ln (u a b : V3) (h : ∃ c : Fin 2 → ZMod 2, c 0 • a + c 1 • b = u) :
    pt u ≤ ln a b := by
  unfold pt
  rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_ln]
  exact h

lemma f_meetC : l12 ⊓ lC ≤ p12 := by
  intro x hx
  rw [l12, lC, Submodule.mem_inf, mem_ln, mem_ln] at hx; rw [p12, mem_pt]
  revert x hx; decide

lemma f_meetB : l13 ⊓ lB ≤ p13 := by
  intro x hx
  rw [l13, lB, Submodule.mem_inf, mem_ln, mem_ln] at hx; rw [p13, mem_pt]
  revert x hx; decide

lemma f_meetA : l23 ⊓ lA ≤ p23 := by
  intro x hx
  rw [l23, lA, Submodule.mem_inf, mem_ln, mem_ln] at hx; rw [p23, mem_pt]
  revert x hx; decide


lemma f_p1l12 : p1 ≤ l12 := pt_le_ln _ _ _ (by decide)
lemma f_p2l12 : p2 ≤ l12 := pt_le_ln _ _ _ (by decide)
lemma f_p1l13 : p1 ≤ l13 := pt_le_ln _ _ _ (by decide)
lemma f_p3l13 : p3 ≤ l13 := pt_le_ln _ _ _ (by decide)
lemma f_p2l23 : p2 ≤ l23 := pt_le_ln _ _ _ (by decide)
lemma f_p3l23 : p3 ≤ l23 := pt_le_ln _ _ _ (by decide)
lemma f_p1lA : p1 ≤ lA := pt_le_ln _ _ _ (by decide)
lemma f_p7lA : p7 ≤ lA := pt_le_ln _ _ _ (by decide)
lemma f_p2lB : p2 ≤ lB := pt_le_ln _ _ _ (by decide)
lemma f_p7lB : p7 ≤ lB := pt_le_ln _ _ _ (by decide)
lemma f_p3lC : p3 ≤ lC := pt_le_ln _ _ _ (by decide)
lemma f_p7lC : p7 ≤ lC := pt_le_ln _ _ _ (by decide)
lemma f_p12lD : p12 ≤ lD := pt_le_ln _ _ _ (by decide)
lemma f_p13lD : p13 ≤ lD := pt_le_ln _ _ _ (by decide)
lemma f_p23lD : p23 ≤ lD := pt_le_ln _ _ _ (by decide)

lemma nF_lD : nF lD = 2 := nF_ln _ _ (by decide)

/-- The rank function of the Fano lattice is not realizable over `ℂ`. -/
theorem fano_not_realizable : ¬ Realizable ℂ FL nF := by
  rintro ⟨W, _, _, V, hr, hm⟩
  have hmono : ∀ a b : FL, a ≤ b → V a ≤ V b := by
    intro a b h
    have := hm a b
    rw [inf_eq_left.mpr h] at this
    rw [this]; exact inf_le_right
  have hbot : V ⊥ = ⊥ := by
    rw [← Submodule.rank_eq_zero, hr, nF_bot]; simp
  have mem_bot_of : ∀ (a b : FL) (x : W), a ⊓ b = ⊥ → x ∈ V a → x ∈ V b → x = 0 := by
    intro a b x h ha hb
    have hx : x ∈ V (a ⊓ b) := by rw [hm]; exact ⟨ha, hb⟩
    rw [h, hbot] at hx
    exact (Submodule.mem_bot ℂ).1 hx
  have hne : ∀ a : FL, nF a ≠ 0 → ∃ v ∈ V a, v ≠ 0 := by
    intro a ha
    apply Submodule.exists_mem_ne_zero_of_ne_bot
    intro h
    have := hr a
    rw [h, rank_bot] at this
    exact ha (by exact_mod_cast this.symm)
  obtain ⟨v1, hv1, hv1'⟩ := hne p1 (by rw [p1, nF_pt _ (by decide)]; norm_num)
  obtain ⟨v2, hv2, hv2'⟩ := hne p2 (by rw [p2, nF_pt _ (by decide)]; norm_num)
  obtain ⟨v3, hv3, hv3'⟩ := hne p3 (by rw [p3, nF_pt _ (by decide)]; norm_num)
  obtain ⟨v7, hv7, hv7'⟩ := hne p7 (by rw [p7, nF_pt _ (by decide)]; norm_num)
  -- v1, v2, v3 are linearly independent
  have hind : ∀ a b c : ℂ, a • v1 + b • v2 + c • v3 = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
    intro a b c h
    have hc : c • v3 = 0 := by
      apply mem_bot_of p3 l12 _ f_p3l12 (Submodule.smul_mem _ _ hv3)
      have : c • v3 = -(a • v1 + b • v2) := by
        rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
      rw [this]
      exact Submodule.neg_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (hmono _ _ f_p1l12 hv1))
        (Submodule.smul_mem _ _ (hmono _ _ f_p2l12 hv2)))
    have c0 : c = 0 := (smul_eq_zero.1 hc).resolve_right hv3'
    subst c0
    rw [zero_smul, add_zero] at h
    have ha : a • v1 = 0 := by
      apply mem_bot_of p1 p2 _ f_p1p2 (Submodule.smul_mem _ _ hv1)
      rw [eq_neg_of_add_eq_zero_left h]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ hv2)
    have a0 : a = 0 := (smul_eq_zero.1 ha).resolve_right hv1'
    subst a0
    rw [zero_smul, zero_add] at h
    exact ⟨rfl, (smul_eq_zero.1 h).resolve_right hv2', rfl⟩
  have hli : LinearIndependent ℂ ![v1, v2, v3] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hg
    obtain ⟨h0, h1, h2⟩ := hind _ _ _ hg
    intro i; fin_cases i <;> simp [h0, h1, h2]
  have hrtop : Module.rank ℂ (V ⊤) = ((3 : ℕ) : Cardinal) := by rw [hr, nF_top]
  have : FiniteDimensional ℂ (V ⊤) := FiniteDimensional.of_rank_eq_nat hrtop
  have hT : Submodule.span ℂ (Set.range ![v1, v2, v3]) = V ⊤ := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hmono _ _ le_top hv1
      · exact hmono _ _ le_top hv2
      · exact hmono _ _ le_top hv3
    · rw [finrank_span_eq_card hli, Module.finrank_eq_of_rank_eq hrtop]; simp
  have h7 : v7 ∈ Submodule.span ℂ (Set.range ![v1, v2, v3]) := by
    rw [hT]; exact hmono _ _ le_top hv7
  rw [Submodule.mem_span_range_iff_exists_fun] at h7
  obtain ⟨c, hc⟩ := h7
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hc
  -- hc : c 0 • v1 + c 1 • v2 + c 2 • v3 = v7
  have ha : c 0 ≠ 0 := by
    intro h0
    apply hv7'
    apply mem_bot_of p7 l23 _ f_p7l23 hv7
    rw [← hc, h0, zero_smul, zero_add]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hmono _ _ f_p2l23 hv2))
      (Submodule.smul_mem _ _ (hmono _ _ f_p3l23 hv3))
  have hb : c 1 ≠ 0 := by
    intro h0
    apply hv7'
    apply mem_bot_of p7 l13 _ f_p7l13 hv7
    rw [← hc, h0, zero_smul, add_zero]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hmono _ _ f_p1l13 hv1))
      (Submodule.smul_mem _ _ (hmono _ _ f_p3l13 hv3))
  have hcc : c 2 ≠ 0 := by
    intro h0
    apply hv7'
    apply mem_bot_of p7 l12 _ f_p7l12 hv7
    rw [← hc, h0, zero_smul, add_zero]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hmono _ _ f_p1l12 hv1))
      (Submodule.smul_mem _ _ (hmono _ _ f_p2l12 hv2))
  set u1 := c 0 • v1 with hu1
  set u2 := c 1 • v2 with hu2
  set u3 := c 2 • v3 with hu3
  have mu1 : u1 ∈ V p1 := Submodule.smul_mem _ _ hv1
  have mu2 : u2 ∈ V p2 := Submodule.smul_mem _ _ hv2
  have mu3 : u3 ∈ V p3 := Submodule.smul_mem _ _ hv3
  have m12 : u1 + u2 ∈ V p12 := by
    apply hmono _ _ f_meetC
    rw [hm]
    refine ⟨Submodule.add_mem _ (hmono _ _ f_p1l12 mu1) (hmono _ _ f_p2l12 mu2), ?_⟩
    have : u1 + u2 = v7 - u3 := by rw [← hc]; abel
    rw [this]
    exact Submodule.sub_mem _ (hmono _ _ f_p7lC hv7) (hmono _ _ f_p3lC mu3)
  have m13 : u1 + u3 ∈ V p13 := by
    apply hmono _ _ f_meetB
    rw [hm]
    refine ⟨Submodule.add_mem _ (hmono _ _ f_p1l13 mu1) (hmono _ _ f_p3l13 mu3), ?_⟩
    have : u1 + u3 = v7 - u2 := by rw [← hc]; abel
    rw [this]
    exact Submodule.sub_mem _ (hmono _ _ f_p7lB hv7) (hmono _ _ f_p2lB mu2)
  have m23 : u2 + u3 ∈ V p23 := by
    apply hmono _ _ f_meetA
    rw [hm]
    refine ⟨Submodule.add_mem _ (hmono _ _ f_p2l23 mu2) (hmono _ _ f_p3l23 mu3), ?_⟩
    have : u2 + u3 = v7 - u1 := by rw [← hc]; abel
    rw [this]
    exact Submodule.sub_mem _ (hmono _ _ f_p7lA hv7) (hmono _ _ f_p1lA mu1)
  have hw : LinearIndependent ℂ ![u1 + u2, u1 + u3, u2 + u3] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hg
    have hg' : ((g 0 + g 1) * c 0) • v1 + ((g 0 + g 2) * c 1) • v2
        + ((g 1 + g 2) * c 2) • v3 = 0 := by
      rw [← hg, hu1, hu2, hu3]
      simp only [mul_smul, add_smul, smul_add]
      abel
    obtain ⟨e0, e1, e2⟩ := hind _ _ _ hg'
    have k0 : g 0 + g 1 = 0 := (mul_eq_zero.1 e0).resolve_right ha
    have k1 : g 0 + g 2 = 0 := (mul_eq_zero.1 e1).resolve_right hb
    have k2 : g 1 + g 2 = 0 := (mul_eq_zero.1 e2).resolve_right hcc
    intro i
    fin_cases i
    · show g 0 = 0
      linear_combination (k0 + k1 - k2) / 2
    · show g 1 = 0
      linear_combination (k0 - k1 + k2) / 2
    · show g 2 = 0
      linear_combination (-k0 + k1 + k2) / 2
  have hrD : Module.rank ℂ (V lD) = ((2 : ℕ) : Cardinal) := by rw [hr, nF_lD]
  have : FiniteDimensional ℂ (V lD) := FiniteDimensional.of_rank_eq_nat hrD
  have hle : Submodule.span ℂ (Set.range ![u1 + u2, u1 + u3, u2 + u3]) ≤ V lD := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hmono _ _ f_p12lD m12
    · exact hmono _ _ f_p13lD m13
    · exact hmono _ _ f_p23lD m23
  have := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hw, Module.finrank_eq_of_rank_eq hrD] at this
  simp at this

end MO294648

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_294648.main) := by
  intro h
  exact MO294648.fano_not_realizable
    (h ℂ MO294648.FL (MO294648.submodule_isArguesian _ _) MO294648.nF
      MO294648.nF_mono MO294648.nF_super)

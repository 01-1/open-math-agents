import OMAStatements.S_mo_435603
import Mathlib
open OMA.S_mo_435603
section
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
private lemma monoA (x : V) {f g : V → ℝ} (h : ∀ y, f y ≤ g y) : avg G x f ≤ avg G x g := by
 unfold avg
 gcongr with y
 exact h y
private lemma constA (x : V) (c : ℝ) (hc : 0 ≤ c) : avg G x (fun _ => c) ≤ c := by
 unfold avg
 simp only [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
 by_cases h : (G.degree x : ℝ) = 0
 · simp [h,hc]
 · rw [mul_comm, mul_div_cancel_right₀ _ h]
private lemma scaleA (x : V) (c : ℝ) (f : V → ℝ) : avg G x (fun y => c*f y) = c*avg G x f := by
 unfold avg
 rw [← Finset.mul_sum]; ring
omit [Fintype V] [DecidableRel G.Adj] in
private lemma closer (x r : V) (ht : G.IsTree) (hx : x ≠ r) : ∃ y, G.Adj x y ∧ G.dist y r + 1 ≤ G.dist x r := by
 obtain ⟨w,hw⟩ := (ht.connected.preconnected x r).exists_walk_length_eq_dist
 cases w with
 | nil => contradiction
 | @cons _ y _ h q => exact ⟨y,h,(Nat.succ_le_succ (SimpleGraph.dist_le q)).trans_eq hw⟩
end
theorem OMA.solution : type_of% @OMA.S_mo_435603.main := by
 intro V _ G _ _ _ r ht
 let D := Finset.univ.sup (fun x => G.dist x r)
 let b : ℝ := 2 * Fintype.card V
 let C := b^(D+1)
 let p := fun x : V => b^(D - G.dist x r)
 let H := fun x : V => C - p x
 have hb : 1 ≤ b := by
  dsimp [b]
  have h : 1 < (Fintype.card V : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := V))
  linarith
 have hp (x) : 1 ≤ p x := one_le_pow₀ hb
 have hC : 1 ≤ C := one_le_pow₀ hb
 have hH (x) : 0 ≤ H x := sub_nonneg.mpr (pow_le_pow_right₀ hb (show D - G.dist x r ≤ D+1 by omega))
 have hHC (x) : H x ≤ C := by dsimp only [H]; linarith [hp x]
 have drift (x) (hx : x ≠ r) : 1 + avg G x H ≤ H x := by
  obtain ⟨y,h,hd⟩ := closer G x r ht hx
  have hy := (G.mem_neighborFinset x y).mpr h
  have he : G.dist x r ≤ D := Finset.le_sup (f := fun z => G.dist z r) (Finset.mem_univ x)
  have hyp : b * p x ≤ p y := by
   dsimp only [p]; rw [← pow_succ']; apply pow_le_pow_right₀ hb; omega
  have hs := Finset.single_le_sum (s := G.neighborFinset x) (f := p) (fun i _ => (zero_le_one.trans (hp i))) hy
  have hg : (0:ℝ) < G.degree x := by exact_mod_cast ((G.degree_pos_iff_exists_adj x).mpr ⟨y,h⟩)
  have hn : (G.degree x : ℝ) ≤ Fintype.card V := by exact_mod_cast (G.degree_lt_card_verts x).le
  have hh : (G.degree x : ℝ) * (1 + p x) ≤ b * p x := by dsimp only [b]; nlinarith [mul_nonneg (sub_nonneg.mpr hn) (le_trans zero_le_one (hp x)), mul_nonneg hg.le (sub_nonneg.mpr (hp x))]
  unfold avg; dsimp only [H]; rw [Finset.sum_sub_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
  rw [← le_sub_iff_add_le', div_le_iff₀ hg]; nlinarith [hh.trans (hyp.trans hs)]
 let K := 2*C+1
 have hK : 0 ≤ K := by dsimp only [K]; linarith
 have bounds (k : ℕ) : ∀ x, (moments G r k x).1 ≤ H x ∧ (moments G r k x).2 ≤ K*H x := by
  induction k with
  | zero => intro x; exact ⟨hH x,mul_nonneg hK (hH x)⟩
  | succ k ih =>
   intro x; by_cases hx : x = r
   · simp [moments,hx,hH,mul_nonneg hK (hH r)]
   simp only [moments,if_neg hx]
   have a := monoA G x (fun y => (ih y).1)
   have a' := monoA G x (fun y => ((ih y).1).trans (hHC y))
   have ac := a'.trans (constA G x C (zero_le_one.trans hC))
   have d := monoA G x (fun y => (ih y).2); rw [scaleA] at d
   constructor
   · linarith [drift x hx]
   · have e := mul_le_mul_of_nonneg_left (drift x hx) hK
     dsimp only [K] at e d ⊢; nlinarith
 apply iSup_le; intro k; apply ENNReal.ofReal_le_ofReal
 have a := (monoA G r (fun y => ((bounds k y).1).trans (hHC y))).trans (constA G r C (zero_le_one.trans hC))
 have d := (monoA G r (fun y => ((bounds k y).2).trans (mul_le_mul_of_nonneg_left (hHC y) hK))).trans (constA G r (K*C) (mul_nonneg hK (zero_le_one.trans hC)))
 change _ ≤ (2*C+1)^2
 dsimp only [K] at d; nlinarith

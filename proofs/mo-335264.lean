import OMAStatements.S_mo_335264

namespace OMA.P_mo_335264

open OMA.S_mo_335264

private lemma minima_add_neg_le (h : Point → ℝ) :
    ∀ l : List Point, minima h l + minima (fun z => -h z) l ≤ l.length - 2
  | [] => by simp [minima]
  | [_] => by simp [minima]
  | [_, _] => by simp [minima]
  | a :: b :: c :: rest => by
    have ih := minima_add_neg_le h (b :: c :: rest)
    simp only [minima, List.length_cons] at ih ⊢
    have h12 : (if h b < h a ∧ h b < h c then 1 else 0) +
        (if -h b < -h a ∧ -h b < -h c then 1 else 0) ≤ 1 := by
      split_ifs with hmin hmax
      · linarith [hmin.1, hmax.1]
      · omega
      · omega
      · omega
    omega

end OMA.P_mo_335264

open OMA.S_mo_335264 OMA.P_mo_335264 in
theorem OMA.solution : type_of% @OMA.S_mo_335264.main := by
  intro h t x y lo hi _ _ _ hx hy _ _ _ hhi hmin1 hmin2 hmin_sum piece hpiece _
  have hlo_ge : 3 ≤ lo.length := by
    have hle := minima_add_neg_le h (cut x y lo)
    have hlen : (cut x y lo).length = lo.length + 2 := by simp [cut]
    omega
  have hhi_min : 1 ≤ minima h (cut y x hi) := by omega
  have hhi_ge : 3 ≤ hi.length := by
    rcases hi with _ | ⟨w₁, _ | ⟨w₂, _ | ⟨w₃, rest⟩⟩⟩
    · simp [cut, minima] at hhi_min
    · have hw1 : t < h w₁ := hhi w₁ (by simp)
      have h1 : ¬ (h w₁ < h y ∧ h w₁ < h x) := fun c => by linarith [c.1, hy]
      simp only [cut, List.cons_append, List.nil_append, minima, h1, ↓reduceIte, add_zero] at hhi_min
      omega
    · have hw1 : t < h w₁ := hhi w₁ (by simp)
      have hw2 : t < h w₂ := hhi w₂ (by simp)
      have h1 : ¬ (h w₁ < h y ∧ h w₁ < h w₂) := fun c => by linarith [c.1, hy]
      have h2 : ¬ (h w₂ < h w₁ ∧ h w₂ < h x) := fun c => by linarith [c.2, hx]
      simp only [cut, List.cons_append, List.nil_append, minima, h1, h2, ↓reduceIte, add_zero] at hhi_min
      omega
    · simp
  rcases hpiece with rfl | rfl <;> simp [cut] <;> omega

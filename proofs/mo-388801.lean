import OMAStatements.S_mo_388801

open scoped BigOperators
open OMA.S_mo_388801

namespace OMA.Mo388801

private def edge (b : Fin 5) (j : Fin 4) : Fin 20 := ⟨4 * b.val + j.val, by omega⟩

private def edges : Finset (Fin 4 → Fin 20) := Finset.univ.image edge

private def home (v : Fin 20) : Fin 5 := ⟨v.val / 4, by omega⟩

private theorem row (v : Fin 20) :
    edges.filter (fun e => v ∈ Finset.univ.image e) = {edge (home v)} := by
  have h : ∀ v : Fin 20, ∀ b : Fin 5,
      (v ∈ Finset.univ.image (edge b)) ↔ b = home v := by decide +kernel
  ext e
  simp only [Finset.mem_filter, edges, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨b, rfl⟩, hb⟩
    rw [(h v b).mp (by simpa only [Finset.mem_image, Finset.mem_univ, true_and] using hb)]
  · rintro rfl
    exact ⟨⟨home v, rfl⟩, by
      simpa only [Finset.mem_image, Finset.mem_univ, true_and] using (h v (home v)).mpr rfl⟩

private theorem apart (v : Fin 20) :
    (Finset.univ.filter (fun j : Fin 4 => edge (home v) j ≠ v)).card = 3 := by
  have h : ∀ v : Fin 20,
      (Finset.univ.filter (fun j : Fin 4 => edge (home v) j ≠ v)).card = 3 := by decide +kernel
  exact h v

private theorem radius : IsRadius edges 1 := by
  constructor
  · refine ⟨1, ⟨fun _ => 1, ⟨0, by norm_num⟩, ?_⟩, by simp⟩
    intro v
    rw [row]
    simp
  · rintro z ⟨x, ⟨w, hw⟩, hx⟩
    obtain ⟨v, _, hv⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 20))
      (fun v => ‖x v‖) Finset.univ_nonempty
    have hp : 0 < ‖x v‖ := (norm_pos_iff.mpr hw).trans_le (hv w (Finset.mem_univ _))
    specialize hx v
    rw [row, Finset.sum_singleton] at hx
    have hprod : (∏ j ∈ Finset.univ.filter (fun j : Fin 4 => edge (home v) j ≠ v),
        ‖x (edge (home v) j)‖) ≤ ‖x v‖ ^ 3 := by
      calc
        _ ≤ ∏ _j ∈ Finset.univ.filter (fun j : Fin 4 => edge (home v) j ≠ v), ‖x v‖ :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => hv _ (Finset.mem_univ _))
        _ = _ := by rw [Finset.prod_const, apart]
    have hnorm := congrArg (fun z : ℂ => ‖z‖) hx
    simp only [norm_prod, norm_mul, norm_pow] at hnorm
    norm_num at hnorm
    rw [hnorm] at hprod
    have hb : ‖z‖ * ‖x v‖ ^ 3 ≤ 1 * ‖x v‖ ^ 3 := by simpa only [one_mul] using hprod
    exact le_of_mul_le_mul_right hb (pow_pos hp 3)

private def spike (v : Fin 20) : ℂ := if v.val < 4 then 1 else 0

private theorem ln : UniformL2 spike = Real.sqrt (1 / 5) := by
  norm_num [UniformL2, spike, Fin.sum_univ_succ]

private theorem numerator : (∑ e ∈ edges, ∏ j, spike (e j)) = 1 := by
  rw [edges, Finset.sum_image]
  · norm_num [spike, edge, Fin.sum_univ_succ, Fin.prod_univ_succ]
  · intro a _ b _ h
    apply Fin.ext
    have h0 := congrArg (fun f : Fin 4 → Fin 20 => (f 0).val) h
    simp [edge] at h0
    omega

end OMA.Mo388801

open OMA.Mo388801 in
/-- Five disjoint 4-edges, with all four functions equal to the indicator of one edge. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_388801.main) := by
  intro h
  have hm : ∀ b : Fin 5, ∀ i j : Fin 4, i < j → edge b i < edge b j := by decide +kernel
  have hs : ∀ e ∈ edges, StrictMono e := by
    intro e he
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp he
    exact fun _ _ hij => hm _ _ _ hij
  have hd : ∀ v : Fin 20, (edges.filter (fun e => v ∈ Finset.univ.image e)).card = 1 := by
    intro v
    rw [row]
    simp
  have hi := h 20 4 1 (by decide) (by decide) edges hs hd 1 radius (fun _ => spike)
  rw [numerator] at hi
  simp only [ln, Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_one, one_mul] at hi
  have hsqrt : (Real.sqrt (1 / 5)) ^ 2 = (1 / 5 : ℝ) := Real.sq_sqrt (by norm_num)
  rw [show (Real.sqrt (1 / 5)) ^ 4 = ((Real.sqrt (1 / 5)) ^ 2) ^ 2 by ring, hsqrt] at hi
  norm_num at hi

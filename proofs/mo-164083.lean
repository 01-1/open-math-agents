import OMAStatements.S_mo_164083

namespace OMA.X_mo_164083

open OMA.S_mo_164083

variable {n : ℕ} (F : Rows n)

theorem le_upper {i j : Fin (n + 1)} (t : Fin (n + 1)) (h : i ≤ j) : F j t ≤ upper F i t :=
  Finset.le_sup' (f := fun j => F j t) (Finset.mem_Ici.mpr h)

theorem upper_le {i t : Fin (n + 1)} {c : ℝ} (h : ∀ j, i ≤ j → F j t ≤ c) : upper F i t ≤ c :=
  Finset.sup'_le _ _ (fun j hj => h j (Finset.mem_Ici.mp hj))

theorem upper_eq (i t : Fin (n + 1)) : ∃ j, i ≤ j ∧ upper F i t = F j t := by
  obtain ⟨j, hj, e⟩ := Finset.exists_mem_eq_sup' (⟨i, Finset.mem_Ici.mpr le_rfl⟩ : (Finset.Ici i).Nonempty)
    (fun j => F j t)
  exact ⟨j, Finset.mem_Ici.mp hj, e⟩

theorem lower_le {i j : Fin (n + 1)} (t : Fin (n + 1)) (h : j ≤ i) : lower F i t ≤ F j t :=
  Finset.inf'_le (f := fun j => F j t) (Finset.mem_Iic.mpr h)

theorem le_lower {i t : Fin (n + 1)} {c : ℝ} (h : ∀ j, j ≤ i → c ≤ F j t) : c ≤ lower F i t :=
  Finset.le_inf' _ _ (fun j hj => h j (Finset.mem_Iic.mp hj))

theorem lower_eq (i t : Fin (n + 1)) : ∃ j, j ≤ i ∧ lower F i t = F j t := by
  obtain ⟨j, hj, e⟩ := Finset.exists_mem_eq_inf' (⟨i, Finset.mem_Iic.mpr le_rfl⟩ : (Finset.Iic i).Nonempty)
    (fun j => F j t)
  exact ⟨j, Finset.mem_Iic.mp hj, e⟩

theorem kernel_proj (hF : IsKernel F) : IsKernel (project F) := by
  obtain ⟨h01, hmono, hlast⟩ := hF
  refine ⟨fun i t => ?_, fun i => ?_, fun i => ?_⟩
  · obtain ⟨j, _, ej⟩ := upper_eq F i t
    obtain ⟨k, _, ek⟩ := lower_eq F i t
    have := h01 j t
    have := h01 k t
    unfold project
    rw [ej, ek]
    constructor <;> linarith
  · intro t t' htt
    have hu : upper F i t ≤ upper F i t' :=
      upper_le F fun j hj => (hmono j htt).trans (le_upper F t' hj)
    have hl : lower F i t ≤ lower F i t' :=
      le_lower F fun j hj => (lower_le F t hj).trans (hmono j htt)
    unfold project
    linarith
  · obtain ⟨j, _, ej⟩ := upper_eq F i (Fin.last n)
    obtain ⟨k, _, ek⟩ := lower_eq F i (Fin.last n)
    unfold project
    rw [ej, ek, hlast j, hlast k]
    norm_num

theorem stoch_proj : StochMonotone (project F) := by
  intro t i i' hii
  have hu : upper F i' t ≤ upper F i t :=
    upper_le F fun j hj => le_upper F t (hii.trans hj)
  have hl : lower F i' t ≤ lower F i t :=
    le_lower F fun j hj => lower_le F t (hj.trans hii)
  show (upper F i' t + lower F i' t) / 2 ≤ (upper F i t + lower F i t) / 2
  linarith

theorem fwd {ε : ℝ} (h : ∀ i j t, i ≤ j → F j t - F i t ≤ 2 * ε) : Within F (project F) ε := by
  intro i t
  have hu1 : upper F i t ≤ F i t + 2 * ε := upper_le F fun j hj => by
    have := h i j t hj; linarith
  have hu2 : F i t ≤ upper F i t := le_upper F t le_rfl
  obtain ⟨k, hk, ek⟩ := lower_eq F i t
  have hl1 : F i t - lower F i t ≤ 2 * ε := by rw [ek]; exact h k i t hk
  have hl2 : lower F i t ≤ F i t := lower_le F t le_rfl
  unfold project
  rw [abs_le]
  constructor <;> linarith

theorem bwd {ε : ℝ} (G : Rows n) (hG : StochMonotone G) (hW : Within F G ε) :
    ∀ i j t, i ≤ j → F j t - F i t ≤ 2 * ε := by
  intro i j t hij
  have h1 := abs_le.mp (hW i t)
  have h2 := abs_le.mp (hW j t)
  have h3 : G j t ≤ G i t := hG t hij
  linarith [h1.1, h1.2, h2.1, h2.2]

end OMA.X_mo_164083

open OMA.X_mo_164083 in
theorem OMA.solution : type_of% @OMA.S_mo_164083.main := by
  intro n F hF
  refine ⟨kernel_proj F hF, stoch_proj F, fun ε _ => ⟨⟨fwd F, bwd F _ (stoch_proj F)⟩, ?_⟩⟩
  intro G _ hG hW
  exact fwd F (bwd F G hG hW)

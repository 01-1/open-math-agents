import OMAStatements.S_mo_91238
import Mathlib
open OMA.S_mo_91238
private theorem bd (d : ℕ) {x : List ℚ} {r : ℚ} (h : r ∈ x) : mark d r ≤ threshold d x := by
  induction x with
  | nil => simp at h
  | cons a l ih =>
    change mark d r ≤ max (mark d a) (threshold d l)
    rcases List.mem_cons.mp h with e|e
    · subst r; exact le_max_left ..
    · exact (ih e).trans (le_max_right ..)
private theorem above {d : ℕ} {x : List ℚ} {r : ℚ} (h : r ∈ x) (p : threshold d x < r) : Multiple d r := by
  by_contra n
  have b := bd d h
  simp [mark,n] at b
  linarith [b.2]
private theorem plusM {d : ℕ} {r : ℚ} (h : Multiple d r) : Multiple d (r+d) := by
  obtain ⟨k,rfl⟩ := h
  refine ⟨k+1, ?_⟩; push_cast; ring
private theorem same (d : ℕ) (x : List ℚ) : threshold d (upperShift d x) = threshold d x := by
  unfold threshold upperShift
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro r hr
  change mark d (move d (threshold d x) r) = mark d r
  by_cases p : threshold d x < r
  · have h := above hr p
    simp [move,p,mark,h,plusM h]
  · simp [move,p]
private theorem paired {z : List ℚ} {f : ℚ → ℚ} {P : ℚ → ℚ → Prop} (h : ∀ a ∈ z, P a (f a)) : List.Forall₂ P z (z.map f) := by
  induction z with
  | nil => constructor
  | cons a z ih => exact .cons (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))
private theorem ord (d : ℕ) (c a b : ℚ) : a < b ↔ move d c a < move d c b := by
  unfold move; split_ifs <;> constructor <;> intro h <;> linarith [Nat.cast_nonneg (α := ℚ) d]
private theorem oneM {d : ℕ} (hd : 0 < d) {r : ℚ} (h : Multiple d r) : Multiple 1 r := by
  obtain ⟨k,rfl⟩ := h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  refine ⟨k*j+k+j, ?_⟩; push_cast; ring
 theorem OMA.solution : type_of% @OMA.S_mo_91238.main := by
  constructor
  · intro d hd x
    let f := move d (threshold d x)
    have eqn : upperShift d x ++ upperShift d (upperShift d x) = (x ++ upperShift d x).map f := by
      rw [List.map_append]
      change x.map f ++ (upperShift d x).map (move d (threshold d (upperShift d x))) = _
      rw [same]
    unfold Related
    rw [eqn]
    apply paired
    intro r hr
    have hm : threshold d x < r → Multiple d r := by
      intro h
      rcases List.mem_append.mp hr with h1|h2
      · exact above h1 h
      · rw [← same d x] at h; exact above h2 h
    refine ⟨?_, ?_, paired (fun u _ => ord d _ r u)⟩
    · intro h; by_cases p : threshold d x < r
      · exact (by simpa [f,move,p] using oneM hd (plusM (hm p)))
      · simpa [f,move,p] using h
    · intro h; have p : ¬ threshold d x < r := fun hp => h (oneM hd (hm hp)); simp [f,move,p]
  · intro e
    have h := congrFun e [2]
    have a : Multiple 2 2 := ⟨0, by norm_num⟩
    have b : Multiple 1 2 := ⟨1, by norm_num⟩
    norm_num [upperShift,threshold,mark,a,b,move] at h
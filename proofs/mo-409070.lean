import OMAStatements.S_mo_409070

namespace OMA.MinorOrder409070

/-- The oriented area of two columns. -/
def area (a b : ℝ × ℝ) : ℝ := a.1 * b.2 - b.1 * a.2

private theorem plucker (a b c d : ℝ × ℝ) :
    area a b * area c d = area a c * area b d - area a d * area b c := by
  unfold area
  ring

private theorem same_side (x y : ℝ) (h : |x - y| < |x|) : 0 < x * y := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h
    obtain ⟨hl, hr⟩ := abs_lt.mp h
    exact mul_pos (by linarith) (by linarith)
  · rw [abs_of_neg hx] at h
    obtain ⟨hl, hr⟩ := abs_lt.mp h
    exact mul_pos_of_neg_of_neg hx (by linarith)

private theorem opposite_sides (u v : ℝ) (hu : |u| < |u - v|)
    (hv : |v| < |u - v|) : u * v < 0 := by
  rcases le_or_gt u v with huv | huv
  · rw [abs_of_nonpos (sub_nonpos.mpr huv)] at hu hv
    apply mul_neg_of_neg_of_pos
    · linarith [le_abs_self v]
    · linarith [neg_abs_le u]
  · rw [abs_of_pos (sub_pos.mpr huv)] at hu hv
    apply mul_neg_of_pos_of_neg
    · linarith [neg_abs_le v]
    · linarith [le_abs_self u]

private theorem abs_lt_of_opposite (v w : ℝ) (h : v * w < 0) : |v| < |v - w| := by
  rcases mul_neg_iff.mp h with ⟨hv, hw⟩ | ⟨hv, hw⟩
  · rw [abs_of_pos hv, abs_of_pos (by linarith : 0 < v - w)]
    linarith
  · rw [abs_of_neg hv, abs_of_neg (by linarith : v - w < 0)]
    linarith

/-- Four strict product inequalities that no real five-column matrix can realize. -/
theorem obstruction (a b c d e : ℝ × ℝ)
    (h₁ : |area a d * area b c| < |area a c * area b d|)
    (h₂ : |area a c * area b e| < |area a e * area b c|)
    (h₃ : |area a b * area c e| < |area a e * area b c|)
    (h₄ : |area b c * area d e| < |area b d * area c e|) : False := by
  have q₁ := plucker a b c d
  have q₂ := plucker a b c e
  have q₃ := plucker b c d e
  have hx : 0 < (area a c * area b d) * (area a b * area c d) := by
    apply same_side
    rwa [show area a c * area b d - area a b * area c d = area a d * area b c by linarith]
  have hy : (area a c * area b e) * (area a b * area c e) < 0 := by
    apply opposite_sides <;>
      rwa [show area a c * area b e - area a b * area c e = area a e * area b c by linarith]
  have hprod := mul_neg_of_pos_of_neg hx hy
  have hz : (area b d * area c e) * (area b e * area c d) < 0 := by
    by_contra! hn
    have he : 0 ≤ (area a c * area a b)^2 * ((area b d * area c e) * (area b e * area c d)) :=
      mul_nonneg (sq_nonneg _) hn
    linarith only [show (area a c * area a b)^2 * ((area b d * area c e) * (area b e * area c d)) =
      ((area a c * area b d) * (area a b * area c d)) * ((area a c * area b e) * (area a b * area c e)) by ring, he, hprod]
  have hf := abs_lt_of_opposite _ _ hz
  rw [← q₃] at hf
  exact (lt_asymm h₄ hf)

/-- The subscripts follow column order in the strict ordering
12 < 25 < 45 < 34 < 23 < 13 < 14 < 35 < 24 < 15. -/
theorem forbidden (a b c d e : ℝ × ℝ)
    (h₁ : |area a b| < |area b e|) (h₂ : |area b e| < |area d e|)
    (h₃ : |area d e| < |area c d|) (h₄ : |area c d| < |area b c|)
    (h₅ : |area b c| < |area a c|) (h₆ : |area a c| < |area a d|)
    (h₇ : |area a d| < |area c e|) (h₈ : |area c e| < |area b d|)
    (h₉ : |area b d| < |area a e|) : False := by
  apply obstruction a b c d e <;> simp only [abs_mul]
  · rw [mul_comm |area a d|]
    exact mul_lt_mul_of_nonneg_of_pos h₅ (by linarith) (abs_nonneg _) (by linarith [abs_nonneg (area a b)])
  · rw [mul_comm |area a c|, mul_comm |area a e|]
    exact mul_lt_mul_of_nonneg_of_pos (by linarith) (by linarith) (abs_nonneg _) (by linarith [abs_nonneg (area a b)])
  · rw [mul_comm |area a e|]
    exact mul_lt_mul_of_nonneg_of_pos (by linarith) (by linarith) (abs_nonneg _) (by linarith [abs_nonneg (area a b)])
  · rw [mul_comm |area b c|]
    exact mul_lt_mul_of_nonneg_of_pos (by linarith) (by linarith) (abs_nonneg _) (by linarith [abs_nonneg (area a b)])

end OMA.MinorOrder409070

namespace OMA.MinorOrder409070

open OMA.S_mo_409070

def table (i j : Fin 5) : ℕ :=
  match i.val, j.val with
  | 0, 1 => 0
  | 1, 4 => 1
  | 3, 4 => 2
  | 2, 3 => 3
  | 1, 2 => 4
  | 0, 2 => 5
  | 0, 3 => 6
  | 2, 4 => 7
  | 1, 3 => 8
  | 0, 4 => 9
  | _, _ => 10

def orderRank (I : MinorIndex 2 5 2) : ℕ := table (I.2.1 0) (I.2.1 1)

private lemma table_inj : ∀ a b c d : Fin 5,
    a < b → c < d → table a b = table c d → a = c ∧ b = d := by decide

private lemma rows_id (i : Fin 2 → Fin 2) (hi : StrictMono i) : i = id := by
  have h := hi (show (0 : Fin 2) < 1 by decide)
  funext t
  fin_cases t <;> dsimp <;> omega

private lemma orderRank_inj : Function.Injective orderRank := by
  rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ h
  have z : (0 : Fin 2) < 1 := by decide
  obtain ⟨h0, h1⟩ := table_inj _ _ _ _ (hj z) (hl z) h
  apply Prod.ext <;> apply Subtype.ext
  · exact (rows_id i hi).trans (rows_id k hk).symm
  · funext t
    fin_cases t <;> assumption

def minorPair (a b : Fin 5) (hab : a < b) : MinorIndex 2 5 2 :=
  (⟨id, strictMono_id⟩, ⟨![a,b], by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all⟩)

private lemma minorPair_area (X : Matrix (Fin 2) (Fin 5) ℝ) (a b : Fin 5) (hab : a < b) :
    minorAbs X (minorPair a b hab) = |area (X 0 a, X 1 a) (X 0 b, X 1 b)| := by
  rw [minorAbs, Matrix.det_fin_two]
  rfl

end OMA.MinorOrder409070

open OMA.MinorOrder409070 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_409070.main) := by
  intro h
  obtain ⟨X, hX⟩ := h 2 5 2 (by decide) (by decide) (by decide) orderRank orderRank_inj
  have cmp (a b c d : Fin 5) (hab : a < b) (hcd : c < d) (hlt : table a b < table c d) :
      |area (X 0 a, X 1 a) (X 0 b, X 1 b)| < |area (X 0 c, X 1 c) (X 0 d, X 1 d)| := by
    rw [← minorPair_area X a b hab, ← minorPair_area X c d hcd]
    exact (hX _ _).mp hlt
  apply forbidden (X 0 0, X 1 0) (X 0 1, X 1 1) (X 0 2, X 1 2)
    (X 0 3, X 1 3) (X 0 4, X 1 4) <;> apply cmp <;> decide

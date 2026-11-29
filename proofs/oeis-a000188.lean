import OMAStatements.S_oeis_a000188

/-! The same divisibility criterion parameterizes both sets. For squarefree r,
q²r divides a square x² exactly when qr divides x. -/

private theorem squareDvd {q r x : ℕ} (hq : 0 < q) (hr : Squarefree r) :
    q^2*r ∣ x^2 ↔ q*r ∣ x := by
  constructor
  · intro h
    have hx := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ((dvd_mul_right _ r).trans h)
    obtain ⟨y,rfl⟩ := hx
    have hy : r ∣ y^2 := (Nat.mul_dvd_mul_iff_left (pow_pos hq 2)).mp (by simpa only [mul_pow] using h)
    obtain ⟨z,rfl⟩ := (hr.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp hy
    exact ⟨z, by ring⟩
  · rintro ⟨y,rfl⟩
    exact ⟨r*y^2, by ring⟩

open Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a000188.main := by
  intro n hn
  obtain ⟨r,q,rfl,hr⟩ := Nat.sq_mul_squarefree n
  have hq : 0 < q := by by_contra! h; interval_cases q; simp at hn
  have hr0 : 0 < r := hr.ne_zero.bot_lt
  have hqr := Nat.mul_pos hq hr0
  have L : ((range (q^2*r)).filter (fun x => x*x%(q^2*r)=0)) =
      (range q).image (fun y => q*r*y) := by
    ext x
    simp only [mem_filter,mem_range,mem_image,← Nat.dvd_iff_mod_eq_zero,← pow_two,squareDvd hq hr]
    constructor
    · rintro ⟨hx,y,rfl⟩
      exact ⟨y, Nat.lt_of_mul_lt_mul_left (show q*r*y < q*r*q by nlinarith only [hx]), rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨by nlinarith, dvd_mul_right _ _⟩
  have R : ((Icc 1 (q^2*r)).filter (fun k => IsSquare ((q^2*r)*k))) =
      (Icc 1 q).image (fun y => r*y^2) := by
    ext k
    simp only [mem_filter,mem_Icc,mem_image]
    constructor
    · rintro ⟨⟨hk1,hk2⟩,u,hu⟩
      have hd : q^2*r ∣ u^2 := ⟨k, by simpa only [pow_two] using hu.symm⟩
      obtain ⟨y,rfl⟩ := (squareDvd hq hr).mp hd
      have hk : k = r*y^2 := Nat.eq_of_mul_eq_mul_left (show 0 < q^2*r by positivity) (by nlinarith only [hu])
      subst k
      refine ⟨y,⟨?_,(Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp ?_⟩,rfl⟩
      · by_contra! h
        interval_cases y
        simp at hk1
      · exact Nat.le_of_mul_le_mul_left (show r*y^2 ≤ r*q^2 by nlinarith only [hk2]) hr0
    · rintro ⟨y,⟨hy,h⟩,rfl⟩
      exact ⟨⟨Nat.mul_pos hr0 (pow_pos hy 2),by nlinarith [Nat.pow_le_pow_left h 2]⟩, q*r*y, by ring⟩
  rw [L,R,card_image_of_injective,card_image_of_injective]
  · simp
  · intro a b h
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) (Nat.eq_of_mul_eq_mul_left hr0 h)
  · intro a b h
    exact Nat.eq_of_mul_eq_mul_left hqr h

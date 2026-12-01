import OMAStatements.S_mo_423784

/-!
Each rational coordinate has a marked point and countably many copies, and each irrational
coordinate has one point. The distances from a marked point to its copies tend to zero. A
small ball about any copy contains the nearby irrational points. Consequently the irrational
trace of any open set containing the marked points contains the irrational part of a dense
open subset of the real line.
-/

open Set TopologicalSpace
open OMA.S_mo_423784 (Ball IsSymmetric Symmetrizable Perfect)

namespace MO423784

private inductive Point
  | mark : ℚ → Point
  | copy : ℚ → ℕ → Point
  | irrational : {r : ℝ // Irrational r} → Point

private def coord : Point → ℝ
  | .mark q => q
  | .copy q _ => q
  | .irrational r => r

private def marks : Set Point := range Point.mark

@[simp] private lemma mark_mem_marks (q : ℚ) : Point.mark q ∈ marks := ⟨q, rfl⟩

@[simp] private lemma copy_notMem_marks (q : ℚ) (n : ℕ) : Point.copy q n ∉ marks := by
  rintro ⟨p, hp⟩
  cases hp

@[simp] private lemma irrational_notMem_marks (r : {r : ℝ // Irrational r}) :
    Point.irrational r ∉ marks := by
  rintro ⟨p, hp⟩
  cases hp

private noncomputable def scale (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private lemma scale_pos (n : ℕ) : 0 < scale n := by
  unfold scale
  positivity

private lemma scale_antitone : Antitone scale := by
  intro n m h
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)

private noncomputable def fromMark (q : ℚ) : Point → ℝ
  | .mark p => dist (q : ℝ) (p : ℝ)
  | .copy p n => if q = p then scale n else 1
  | .irrational _ => 1

private noncomputable def offDist (x y : Point) : ℝ := by
  classical
  exact if x = y then 0 else if coord x = coord y then 1 else dist (coord x) (coord y)

private noncomputable def symmetric (x y : Point) : ℝ :=
  match x, y with
  | .mark q, y => fromMark q y
  | x, .mark q => fromMark q x
  | x, y => offDist x y

private lemma offDist_symm (x y : Point) : offDist x y = offDist y x := by
  rcases eq_or_ne x y with rfl | hxy
  · rfl
  by_cases hcoord : coord x = coord y
  · simp [offDist, hxy, hxy.symm, hcoord]
  · have hcoord' : coord y ≠ coord x := fun h => hcoord h.symm
    simp [offDist, hxy, hxy.symm, hcoord, hcoord', dist_comm]

private lemma symmetric_comm (x y : Point) : symmetric x y = symmetric y x := by
  cases x <;> cases y <;> simp [symmetric, fromMark, dist_comm, offDist_symm]

@[simp] private lemma symmetric_self (x : Point) : symmetric x x = 0 := by
  cases x <;> simp [symmetric, fromMark, offDist]

private lemma offDist_pos {x y : Point} (h : x ≠ y) : 0 < offDist x y := by
  simp only [offDist, if_neg h]
  split_ifs with hcoord
  · exact zero_lt_one
  · exact dist_pos.mpr hcoord

private lemma symmetric_pos {x y : Point} (h : x ≠ y) : 0 < symmetric x y := by
  cases x <;> cases y <;> simp only [symmetric, fromMark]
  · exact dist_pos.mpr (by simpa using h)
  · split_ifs
    · exact scale_pos _
    · exact zero_lt_one
  · exact zero_lt_one
  · split_ifs
    · exact scale_pos _
    · exact zero_lt_one
  · exact offDist_pos h
  · exact offDist_pos h
  · exact zero_lt_one
  · exact offDist_pos h
  · exact offDist_pos h

private lemma symmetric_isSymmetric : IsSymmetric symmetric := by
  refine ⟨fun x y => ?_, fun x y => ?_, symmetric_comm⟩
  · rcases eq_or_ne x y with rfl | h
    · simp
    · exact (symmetric_pos h).le
  · exact ⟨fun h => by
      by_contra hne
      exact (symmetric_pos hne).ne' h, fun h => h ▸ symmetric_self x⟩

private lemma symmetric_eq_offDist {x y : Point} (hx : x ∉ marks) (hy : y ∉ marks) :
    symmetric x y = offDist x y := by
  cases x <;> cases y <;> simp_all [symmetric]

private lemma offDist_eq_dist_of_ne {x y : Point} (h : coord x ≠ coord y) :
    offDist x y = dist (coord x) (coord y) := by
  have hxy : x ≠ y := fun hxy => h (congrArg coord hxy)
  simp [offDist, hxy, h]

private lemma dist_le_symmetric {x y : Point} (h : symmetric x y < 1) :
    dist (coord x) (coord y) ≤ symmetric x y := by
  by_cases hcoord : coord x = coord y
  · simpa [hcoord] using symmetric_isSymmetric.1 x y
  rcases em (x ∈ marks) with ⟨q, rfl⟩ | hx
  · cases y with
    | mark p => exact le_rfl
    | copy p n =>
      have hqp : q ≠ p := fun hp => hcoord (by simp [coord, hp])
      simp [symmetric, fromMark, hqp] at h
    | irrational r => simp [symmetric, fromMark] at h
  rcases em (y ∈ marks) with ⟨q, rfl⟩ | hy
  · cases x with
    | mark p => exact le_rfl
    | copy p n =>
      have hqp : q ≠ p := fun hp => hcoord (by simp [coord, hp])
      simp [symmetric, fromMark, hqp] at h
    | irrational r => simp [symmetric, fromMark] at h
  rw [symmetric_eq_offDist hx hy, offDist_eq_dist_of_ne hcoord]

private lemma offDist_bound {x y : Point} (h : coord x = coord y → x = y) :
    offDist x y ≤ dist (coord x) (coord y) := by
  rcases eq_or_ne (coord x) (coord y) with heq | hne
  · simp [offDist, h heq]
  · rw [offDist_eq_dist_of_ne hne]

private lemma eq_irrational_of_coord_eq {x : Point} {r : {r : ℝ // Irrational r}}
    (h : coord x = r) : x = .irrational r := by
  cases x with
  | mark q => exact (r.property.ne_rat q h.symm).elim
  | copy q n => exact (r.property.ne_rat q h.symm).elim
  | irrational s => exact congrArg Point.irrational (Subtype.ext h)

private lemma exists_copy_of_coord_eq {x : Point} (hx : x ∉ marks) {q : ℚ}
    (h : coord x = (q : ℝ)) : ∃ n, x = .copy q n := by
  cases x with
  | mark p => exact (hx (mark_mem_marks p)).elim
  | copy p n =>
    have hp : p = q := Rat.cast_injective (α := ℝ) h
    exact ⟨n, by rw [hp]⟩
  | irrational r => exact (r.property.ne_rat q h).elim

local instance pointTopology : TopologicalSpace Point where
  IsOpen U := ∀ x ∈ U, ∃ ε : ℝ, 0 < ε ∧ Ball symmetric x ε ⊆ U
  isOpen_univ := fun _ _ => ⟨1, zero_lt_one, subset_univ _⟩
  isOpen_inter U V hU hV := by
    rintro x ⟨hxU, hxV⟩
    obtain ⟨ε, hε, hsubU⟩ := hU x hxU
    obtain ⟨δ, hδ, hsubV⟩ := hV x hxV
    refine ⟨min ε δ, lt_min hε hδ, fun y hy => ?_⟩
    change symmetric x y < min ε δ at hy
    exact ⟨hsubU (lt_min_iff.mp hy).1, hsubV (lt_min_iff.mp hy).2⟩
  isOpen_sUnion S hS := by
    intro x hx
    obtain ⟨U, hUS, hxU⟩ := mem_sUnion.mp hx
    obtain ⟨ε, hε, hsub⟩ := hS U hUS x hxU
    exact ⟨ε, hε, hsub.trans (subset_sUnion_of_mem hUS)⟩

private lemma isOpen_iff_ball (U : Set Point) :
    IsOpen U ↔ ∀ x ∈ U, ∃ ε : ℝ, 0 < ε ∧ Ball symmetric x ε ⊆ U := Iff.rfl

private lemma symmetrizable : Symmetrizable (X := Point) :=
  ⟨symmetric, symmetric_isSymmetric, isOpen_iff_ball⟩

private lemma isOpen_coord_preimage {V : Set ℝ} (hV : IsOpen V) :
    IsOpen (coord ⁻¹' V) := by
  refine (isOpen_iff_ball _).2 fun x hx => ?_
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hV (coord x) hx
  refine ⟨min ε 1, lt_min hε zero_lt_one, fun y hy => hsub ?_⟩
  change symmetric x y < min ε 1 at hy
  obtain ⟨hyε, hy1⟩ := lt_min_iff.mp hy
  change dist (coord y) (coord x) < ε
  rw [dist_comm]
  exact (dist_le_symmetric hy1).trans_lt hyε

local instance : T1Space Point where
  t1 x := by
    rw [← isOpen_compl_iff]
    refine (isOpen_iff_ball _).2 fun y hy => ?_
    have hne : y ≠ x := hy
    refine ⟨symmetric y x, symmetric_pos hne, fun z hz => ?_⟩
    intro heq
    have hz' : z = x := heq
    subst z
    exact (lt_irrefl (symmetric y x)) hz

private lemma notMem_marks_of_copy_ball {q : ℚ} {n : ℕ} {x : Point}
    (h : x ∈ Ball symmetric (.copy q n) (min 1 (scale n))) : x ∉ marks := by
  rintro ⟨p, rfl⟩
  change (if p = q then scale n else 1) < min 1 (scale n) at h
  split_ifs at h
  · exact (not_lt_of_ge (min_le_right _ _)) h
  · exact (not_lt_of_ge (min_le_left _ _)) h

private lemma isOpen_marks_compl : IsOpen marksᶜ := by
  refine (isOpen_iff_ball _).2 fun x hx => ?_
  cases x with
  | mark q => exact (hx (mark_mem_marks q)).elim
  | copy q n =>
    exact ⟨min 1 (scale n), lt_min zero_lt_one (scale_pos n),
      fun _ hy => notMem_marks_of_copy_ball hy⟩
  | irrational r =>
    refine ⟨1, zero_lt_one, fun y hy => ?_⟩
    rintro ⟨p, rfl⟩
    exact (lt_irrefl (1 : ℝ)) hy

/-- The unmarked points outside the fiber over `q`, together with the specified copy. -/
private def copySheet (q : ℚ) (n : ℕ) : Set Point :=
  {Point.copy q n} ∪ (marksᶜ ∩ coord ⁻¹' ({(q : ℝ)} : Set ℝ)ᶜ)

private lemma isOpen_copySheet (q : ℚ) (n : ℕ) : IsOpen (copySheet q n) := by
  refine (isOpen_iff_ball _).2 fun x hx => ?_
  rcases hx with hx | hx
  · have hxc : x = .copy q n := hx
    subst x
    refine ⟨min 1 (scale n), lt_min zero_lt_one (scale_pos n), fun y hy => ?_⟩
    have hmark := notMem_marks_of_copy_ball hy
    by_cases hcoord : coord y = (q : ℝ)
    · left
      by_contra hne
      have hne' : Point.copy q n ≠ y := fun heq => hne heq.symm
      have hy1 : symmetric (.copy q n) y < 1 :=
        lt_of_lt_of_le hy (min_le_left _ _)
      have hcoord' : coord (.copy q n) = coord y := hcoord.symm
      rw [symmetric_eq_offDist (copy_notMem_marks q n) hmark,
        offDist, if_neg hne', if_pos hcoord'] at hy1
      exact (lt_irrefl (1 : ℝ)) hy1
    · exact Or.inr ⟨hmark, hcoord⟩
  · have hopen := isOpen_marks_compl.inter
      (isOpen_coord_preimage (isClosed_singleton (X := ℝ) (x := (q : ℝ))).isOpen_compl)
    obtain ⟨ε, hε, hball⟩ := (isOpen_iff_ball _).1 hopen x hx
    exact ⟨ε, hε, hball.trans subset_union_right⟩

private def offPatch (V : Set ℝ) : Set Point := marksᶜ ∩ coord ⁻¹' V

private def copyPatch (q : ℚ) (n : ℕ) (V : Set ℝ) : Set Point :=
  copySheet q n ∩ coord ⁻¹' V

/-- The inverse image of `V` with finitely many copies over `q` removed. -/
private def markPatch (q : ℚ) (k : ℕ) (V : Set ℝ) : Set Point :=
  (coord ⁻¹' V) \ range (fun n : Fin k => Point.copy q n)

private lemma isOpen_markPatch (q : ℚ) (k : ℕ) {V : Set ℝ} (hV : IsOpen V) :
    IsOpen (markPatch q k V) :=
  (isOpen_coord_preimage hV).sdiff (finite_range _).isClosed

private lemma off_mem_ball {x y : Point} {ε : ℝ} (hx : x ∉ marks) (hy : y ∉ marks)
    (hfiber : coord x = coord y → x = y) (hyε : coord y ∈ Metric.ball (coord x) ε) :
    y ∈ Ball symmetric x ε := by
  change symmetric x y < ε
  rw [symmetric_eq_offDist hx hy]
  exact (offDist_bound hfiber).trans_lt (by rwa [dist_comm])

private lemma copy_mem_ball {q : ℚ} {n : ℕ} {x : Point} {ε : ℝ} (hx : x ∈ copySheet q n)
    (hε : coord x ∈ Metric.ball (q : ℝ) ε) : x ∈ Ball symmetric (.copy q n) ε := by
  rcases hx with hx | ⟨hx, hcoord⟩
  · change x = .copy q n at hx
    subst x
    exact off_mem_ball (copy_notMem_marks q n) (copy_notMem_marks q n) (fun _ => rfl) hε
  · exact off_mem_ball (copy_notMem_marks q n) hx (fun h => (hcoord h.symm).elim) hε

private lemma copies_of_ball (q : ℚ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ n ≥ k, Point.copy q n ∈ Ball symmetric (.mark q) ε := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  refine ⟨k, fun n hn => ?_⟩
  change (if q = q then scale n else 1) < ε
  rw [if_pos rfl]
  exact (scale_antitone hn).trans_lt (show scale k < ε from hk)

private theorem secondCountable : SecondCountableTopology Point := by
  obtain ⟨C, hC⟩ := TopologicalSpace.exists_seq_basis ℝ
  have hCopen (j : ℕ) : IsOpen (C j) := hC.isOpen (mem_range_self j)
  have findBand (r : ℝ) (ε : ℝ) (hε : 0 < ε) :
      ∃ j, r ∈ C j ∧ C j ⊆ Metric.ball r ε := by
    obtain ⟨_, ⟨j, rfl⟩, hj, hsub⟩ :=
      hC.exists_subset_of_mem_open (Metric.mem_ball_self hε) Metric.isOpen_ball
    exact ⟨j, hj, hsub⟩
  let offBasis := range (fun j => offPatch (C j))
  let copyBasis := range (fun t : ℚ × ℕ × ℕ => copyPatch t.1 t.2.1 (C t.2.2))
  let markBasis := range (fun t : ℚ × ℕ × ℕ => markPatch t.1 t.2.1 (C t.2.2))
  refine (isTopologicalBasis_of_isOpen_of_nhds (s := offBasis ∪ (copyBasis ∪ markBasis))
    ?_ ?_).secondCountableTopology
      ((countable_range _).union ((countable_range _).union (countable_range _)))
  · rintro _ (⟨j, rfl⟩ | (⟨⟨q, n, j⟩, rfl⟩ | ⟨⟨q, k, j⟩, rfl⟩))
    · exact isOpen_marks_compl.inter (isOpen_coord_preimage (hCopen j))
    · exact (isOpen_copySheet q n).inter (isOpen_coord_preimage (hCopen j))
    · exact isOpen_markPatch q k (hCopen j)
  · intro x U hx hU
    obtain ⟨ε, hε, hball⟩ := (isOpen_iff_ball U).1 hU x hx
    cases x with
    | mark q =>
      obtain ⟨k, hk⟩ := copies_of_ball q hε
      obtain ⟨δ, hδ, hcopy⟩ := (isOpen_iff_ball U).1 hU (.copy q k) (hball (hk k le_rfl))
      obtain ⟨j, hqj, hj⟩ := findBand q (min ε δ) (lt_min hε hδ)
      refine ⟨markPatch q k (C j), Or.inr (Or.inr ⟨(q, k, j), rfl⟩), ⟨hqj, ?_⟩, ?_⟩
      · rintro ⟨n, hn⟩
        cases hn
      · rintro y ⟨hy, hremove⟩
        have hnear : dist (coord y) (q : ℝ) < min ε δ := hj hy
        by_cases hmark : y ∈ marks
        · obtain ⟨p, rfl⟩ := hmark
          apply hball
          change dist (q : ℝ) (p : ℝ) < ε
          rw [dist_comm]
          exact (lt_min_iff.mp hnear).1
        · by_cases hcoord : coord y = (q : ℝ)
          · obtain ⟨n, rfl⟩ := exists_copy_of_coord_eq hmark hcoord
            refine hball (hk n (Nat.le_of_not_gt fun hn => ?_))
            exact hremove ⟨⟨n, hn⟩, rfl⟩
          · exact hcopy (copy_mem_ball (Or.inr ⟨hmark, hcoord⟩) (lt_min_iff.mp hnear).2)
    | copy q n =>
      obtain ⟨j, hqj, hj⟩ := findBand q ε hε
      refine ⟨copyPatch q n (C j), Or.inr (Or.inl ⟨(q, n, j), rfl⟩),
        ⟨Or.inl rfl, hqj⟩, ?_⟩
      rintro y ⟨hys, hy⟩
      exact hball (copy_mem_ball hys (hj hy))
    | irrational r =>
      obtain ⟨j, hrj, hj⟩ := findBand r ε hε
      refine ⟨offPatch (C j), Or.inl ⟨j, rfl⟩, ⟨irrational_notMem_marks r, hrj⟩, ?_⟩
      rintro y ⟨hmark, hy⟩
      exact hball (off_mem_ball (irrational_notMem_marks r) hmark
        (fun h => (eq_irrational_of_coord_eq (r := r) h.symm).symm) (hj hy))

/-- The trace on the irrational coordinates, augmented by all rational coordinates. -/
private def realTrace (U : Set Point) : Set ℝ :=
  {r | ∀ hr : Irrational r, Point.irrational ⟨r, hr⟩ ∈ U}

private lemma rat_mem_interior_trace {U : Set Point} (hU : IsOpen U) (hmarks : marks ⊆ U)
    (q : ℚ) : (q : ℝ) ∈ interior (realTrace U) := by
  obtain ⟨ε, hε, hball⟩ := (isOpen_iff_ball U).1 hU (.mark q) (hmarks (mark_mem_marks q))
  obtain ⟨k, hk⟩ := copies_of_ball q hε
  obtain ⟨δ, hδ, hcopy⟩ := (isOpen_iff_ball U).1 hU (.copy q k) (hball (hk k le_rfl))
  refine mem_interior_iff_mem_nhds.2 <|
    Filter.mem_of_superset (Metric.ball_mem_nhds (q : ℝ) hδ) ?_
  intro r hr hirr
  exact hcopy (copy_mem_ball (Or.inr ⟨irrational_notMem_marks ⟨r, hirr⟩, hirr.ne_rat q⟩) hr)

private theorem not_perfect : ¬ Perfect (X := Point) := by
  intro hperfect
  obtain ⟨U, hU, hEq⟩ := (hperfect marks (isOpen_compl_iff.mp isOpen_marks_compl)).eq_iInter_nat
  let V (n : ℕ) := interior (realTrace (U n))
  have hVo (n : ℕ) : IsOpen (V n) := isOpen_interior
  have hVd (n : ℕ) : Dense (V n) := by
    refine (Rat.denseRange_cast (𝕜 := ℝ)).mono ?_
    rintro _ ⟨q, rfl⟩
    exact rat_mem_interior_trace (hU n) (hEq ▸ iInter_subset U n) q
  have hDense := (dense_iInter_of_isOpen hVo hVd).inter_of_Gδ
    (IsGδ.iInter_of_isOpen hVo) IsGδ.setOfPred_irrational dense_irrational
  obtain ⟨r, hr, hirr⟩ := hDense.nonempty
  have hp : Point.irrational ⟨r, hirr⟩ ∈ marks := by
    rw [hEq]
    refine mem_iInter.mpr fun n => ?_
    have htrace : r ∈ realTrace (U n) := interior_subset (mem_iInter.mp hr n)
    exact htrace hirr
  exact irrational_notMem_marks _ hp

end MO423784

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423784.main) := by
  intro h
  exact MO423784.not_perfect (h.2 MO423784.Point MO423784.pointTopology
    MO423784.secondCountable MO423784.symmetrizable)

import OMAStatements.S_mo_182326

namespace Proof_S_mo_182326

open Finset
open scoped Topology

abbrev Seq := ℕ → ℤ

def Tail (n : ℕ) (x : Seq) : Prop := ∀ i < n, x i = 0

def cut (n : ℕ) (x : Seq) : Seq := fun i => if i < n then x i else 0

def basis (i : ℕ) : Seq := Pi.single i 1

def coordinate (i : ℕ) : Seq →+ ℤ where
  toFun x := x i
  map_zero' := rfl
  map_add' _ _ := rfl

def sums (u : ℕ → Seq) (n : ℕ) : Seq := ∑ k ∈ range n, u k

def series (u : ℕ → Seq) : Seq := fun i => sums u (i + 1) i

lemma sums_succ (u : ℕ → Seq) (n : ℕ) : sums u (n + 1) = sums u n + u n :=
  Finset.sum_range_succ _ _

lemma series_agrees {u : ℕ → Seq} (hu : ∀ n, Tail n (u n))
    {i n : ℕ} (hi : i < n) : series u i = sums u n i := by
  induction n, hi using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [sums_succ, Pi.add_apply, hu n i hn, add_zero, ih]

lemma cut_eq_sum (n : ℕ) (x : Seq) :
    cut n x = ∑ k ∈ range n, x k • basis k := by
  classical
  induction n with
  | zero => ext i; simp [cut]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    ext i
    simp only [Pi.add_apply, zsmul_eq_mul]
    by_cases hi : i = n
    · subst i
      simp [cut, basis]
    · have hh : (i < n + 1) = (i < n) := propext (by omega)
      simp [cut, basis, Pi.single_eq_of_ne hi, hh]

lemma cut_mem {H : AddSubgroup Seq} (n : ℕ) (x : Seq) (h : ∀ i < n, basis i ∈ H) :
    cut n x ∈ H := by
  rw [cut_eq_sum]
  exact H.sum_mem fun i hi => H.zsmul_mem (h i (Finset.mem_range.mp hi)) _

lemma tail_sub_cut (n : ℕ) (x : Seq) : Tail n (x - cut n x) := by
  intro i hi
  simp [cut, hi]

/-- If a homomorphism detects every tail, a countable set of ambient sequences
prevents its extension. The successive partial sums exclude one integer value
for the ambient sum at each step. -/
lemma congruence_obstruction {H : AddSubgroup Seq} (h : H →+ ℤ)
    (bad : ∀ n, ∃ y : H, Tail n y.val ∧ h y ≠ 0) :
    ∃ S : Set Seq, S.Countable ∧
      ∀ (K : AddSubgroup Seq) (hle : H ≤ K), S ⊆ (K : Set Seq) →
        ∀ g : K →+ ℤ, g.comp (AddSubgroup.inclusion hle) ≠ h := by
  classical
  choose y htail hnonzero using bad
  let q : ℕ → ℤ := fun n => ((Int.natAbs (h (y n)) + 1 : ℕ) : ℤ)
  let p : ℕ → ℤ := fun n => ∏ k ∈ range n, q k
  have hp_succ (n : ℕ) : p (n + 1) = p n * q n := Finset.prod_range_succ _ _
  have hp (n : ℕ) : p n ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro k _
    dsimp [q]
    positivity
  have hp_dvd {n k : ℕ} (hnk : n ≤ k) : p n ∣ p k := by
    induction k, hnk using Nat.le_induction with
    | base => exact dvd_refl _
    | succ k hk ih => rw [hp_succ]; exact ih.trans (dvd_mul_right _ _)
  let target : ℕ → ℤ := fun n => (Encodable.decode n).getD 0
  let a : ℕ → H := fun n => p n • y n
  let s : ℕ → H := Nat.rec 0 fun n prev =>
    if p (n + 1) ∣ target n - h prev then prev + a n else prev
  let u : ℕ → H := fun n => if p (n + 1) ∣ target n - h (s n) then a n else 0
  have hs (n : ℕ) : s (n + 1) = s n + u n := by
    change (if p (n + 1) ∣ target n - h (s n) then s n + a n else s n) = _
    by_cases hd : p (n + 1) ∣ target n - h (s n) <;> simp [u, hd]
  have hd_bad (n : ℕ) : ¬ p (n + 1) ∣ target n - h (s (n + 1)) := by
    rw [hs]
    by_cases hd : p (n + 1) ∣ target n - h (s n)
    · intro hd'
      have he : p (n + 1) ∣ h (a n) := by
        have he' := hd.sub (by simpa only [map_add, u, if_pos hd] using hd')
        rwa [show target n - h (s n) - (target n - (h (s n) + h (a n))) =
          h (a n) by ring] at he'
      have hsmall : q n ∣ h (y n) := by
        rwa [hp_succ, show h (a n) = p n * h (y n) by simp [a],
          Int.mul_dvd_mul_iff_left (hp n)] at he
      apply hnonzero n
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hsmall
      exact Nat.lt_succ_self _
    · simpa only [u, if_neg hd, add_zero] using hd
  have hu (n : ℕ) : Tail n (u n).val := by
    intro i hi
    by_cases hd : p (n + 1) ∣ target n - h (s n)
    · simp [u, hd, a, Pi.smul_apply, htail n i hi]
    · simp [u, hd]
  have hs_sum (n : ℕ) : (s n).val = sums (fun k => (u k).val) n := by
    induction n with
    | zero => simp [s, sums]
    | succ n ih => rw [hs, sums_succ, ← ih]; rfl
  let z := series fun k => (u k).val
  have hstep (n k i : ℕ) (hnk : n ≤ k) : p n ∣ (u k).val i := by
    by_cases hd : p (k + 1) ∣ target k - h (s k)
    · simpa [u, hd, a, Pi.smul_apply, zsmul_eq_mul] using
        (hp_dvd hnk).trans (dvd_mul_right (p k) ((y k).val i))
    · simp [u, hd]
  have hd_s (n m i : ℕ) (hnm : n ≤ m) : p n ∣ (s m).val i - (s n).val i := by
    induction m, hnm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [hs]
      change p n ∣ ((s m).val i + (u m).val i) - (s n).val i
      rw [add_sub_right_comm]
      exact ih.add (hstep n m i hm)
  have hd_z (n i : ℕ) : p n ∣ z i - (s n).val i := by
    let m := max n (i + 1)
    have hi : i < m := lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right _ _)
    have hz : z i = (s m).val i := (series_agrees hu hi).trans (congrFun (hs_sum m).symm i)
    rw [hz]
    exact hd_s n m i (le_max_left _ _)
  let w : ℕ → Seq := fun n i => (z i - (s n).val i) / p n
  have hw (n : ℕ) : z - (s n).val = p n • w n := by
    funext i
    exact (Int.mul_ediv_cancel' (hd_z n i)).symm
  refine ⟨insert z (Set.range w), (Set.countable_range w).insert z, ?_⟩
  intro K hle hS g hg
  have hzK : z ∈ K := hS (Set.mem_insert z _)
  have hwK (n : ℕ) : w n ∈ K := hS (Set.mem_insert_of_mem _ (Set.mem_range_self n))
  let zK : K := ⟨z, hzK⟩
  obtain ⟨n, hn⟩ := Encodable.surjective_decode_getD ℤ 0 (g zK)
  change target n = g zK at hn
  let m := n + 1
  have heq : zK - AddSubgroup.inclusion hle (s m) = p m • (⟨w m, hwK m⟩ : K) :=
    Subtype.ext (hw m)
  have hh : g (AddSubgroup.inclusion hle (s m)) = h (s m) :=
    DFunLike.congr_fun hg (s m)
  apply hd_bad n
  refine ⟨g ⟨w m, hwK m⟩, ?_⟩
  rw [hn, ← hh, ← map_sub, heq, map_zsmul, zsmul_eq_mul]
  rfl

/-- Specker's finite-coordinate property for integer-valued homomorphisms. -/
lemma hom_finite_prefix (f : Seq →+ ℤ) : ∃ n, ∀ x, Tail n x → f x = 0 := by
  classical
  by_contra! hf
  let H : AddSubgroup Seq := ⊤
  let h := f.comp H.subtype
  obtain ⟨S, _, hS⟩ := congruence_obstruction h fun n => by
    obtain ⟨x, hx, hfx⟩ := hf n
    exact ⟨⟨x, AddSubgroup.mem_top x⟩, hx, hfx⟩
  exact hS H le_rfl (fun x _ => AddSubgroup.mem_top x) h (by ext x; rfl)

lemma hom_eq_on_prefix (f : Seq →+ ℤ) {n : ℕ} (hf : ∀ x, Tail n x → f x = 0)
    {x y : Seq} (hxy : ∀ i < n, x i = y i) : f x = f y := by
  have hz := hf (x - y) fun i hi => by simp [hxy i hi]
  rwa [map_sub, sub_eq_zero] at hz

lemma hom_eq_sum (f : Seq →+ ℤ) {n : ℕ} (hf : ∀ x, Tail n x → f x = 0) (x : Seq) :
    f x = ∑ i ∈ range n, x i * f (basis i) := by
  rw [hom_eq_on_prefix f hf (y := cut n x) (fun i hi => by simp [cut, hi]), cut_eq_sum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, zsmul_eq_mul]
  simp

lemma hom_ext_basis {f g : Seq →+ ℤ} (h : ∀ i, f (basis i) = g (basis i)) : f = g := by
  obtain ⟨n, hf⟩ := hom_finite_prefix f
  obtain ⟨m, hg⟩ := hom_finite_prefix g
  ext x
  rw [hom_eq_sum f (n := max n m) (fun y hy => hf y fun i hi =>
      hy i (lt_of_lt_of_le hi (le_max_left _ _))),
    hom_eq_sum g (n := max n m) (fun y hy => hg y fun i hi =>
      hy i (lt_of_lt_of_le hi (le_max_right _ _)))]
  simp [h]

lemma countable_hom : Countable (Seq →+ ℤ) := by
  classical
  choose n hn using hom_finite_prefix
  let code (f : Seq →+ ℤ) : Σ n : ℕ, Fin n → ℤ := ⟨n f, fun i => f (basis i)⟩
  apply Function.Injective.countable (f := code)
  intro f g hfg
  have he : n f = n g := congrArg Sigma.fst hfg
  have hv (i : Fin (n f)) : f (basis i) = g (basis i) := by
    have hig : (i : ℕ) < n g := he ▸ i.isLt
    have hc := congrArg (fun c : (Σ n : ℕ, Fin n → ℤ) =>
      if hj : (i : ℕ) < c.1 then c.2 ⟨i, hj⟩ else 0) hfg
    simpa only [code, dif_pos i.isLt, dif_pos hig] using hc
  ext x
  rw [hom_eq_sum f (hn f), hom_eq_sum g (hn g), ← he]
  exact Finset.sum_congr rfl fun i hi => by rw [hv ⟨i, Finset.mem_range.mp hi⟩]

def cutHom (H : AddSubgroup Seq) (n : ℕ) (hb : ∀ i < n, basis i ∈ H) : Seq →+ H where
  toFun x := ⟨cut n x, cut_mem n x hb⟩
  map_zero' := Subtype.ext (by ext i; simp [cut])
  map_add' x y := Subtype.ext (by
    ext i
    by_cases hi : i < n <;> simp [cut, hi])

lemma exists_extension_of_finite_prefix {H : AddSubgroup Seq} (hb : ∀ i, basis i ∈ H)
    (h : H →+ ℤ) (hh : ∃ n, ∀ x : H, Tail n x.val → h x = 0) :
    ∃ f : Seq →+ ℤ, f.comp H.subtype = h := by
  obtain ⟨n, hn⟩ := hh
  let c := cutHom H n fun i _ => hb i
  refine ⟨h.comp c, ?_⟩
  ext x
  have hz := hn (x - c x.val) (tail_sub_cut n x.val)
  rw [map_sub, sub_eq_zero] at hz
  exact hz.symm

/-- The lifted inverse coordinates reconstruct a preimage of every sequence. -/
lemma eq_top_of_coordinate_lifts (K : AddSubgroup Seq) (e : K ≃+ Seq)
    (ub : ∀ i, basis i ∈ K)
    (hl : ∀ i, ∃ R : Seq →+ ℤ, ∀ j, R (basis j) = e ⟨basis j, ub j⟩ i) :
    K = ⊤ := by
  classical
  choose R hR using hl
  let F := K.subtype.comp e.symm.toAddMonoidHom
  apply (AddSubgroup.eq_top_iff' K).mpr
  intro x
  let y : Seq := fun i => R i x
  suffices hf : F y = x by
    rw [← hf]
    exact (e.symm y).property
  funext k
  let f := (coordinate k).comp F
  obtain ⟨n, hn⟩ := hom_finite_prefix f
  let g : Seq →+ ℤ := ∑ i ∈ range n, f (basis i) • R i
  have hg (z : Seq) : g z = ∑ i ∈ range n, R i z * f (basis i) := by
    change AddMonoidHom.eval z (∑ i ∈ range n, f (basis i) • R i) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (f (basis i) • R i) z = _
    rw [AddMonoidHom.zsmul_apply]
    simp [mul_comm]
  have hg_eq : g = coordinate k := by
    apply hom_ext_basis
    intro j
    rw [hg]
    simp_rw [hR]
    rw [← hom_eq_sum f hn (e ⟨basis j, ub j⟩)]
    change ((e.symm (e ⟨basis j, ub j⟩) : K) : Seq) k = basis j k
    rw [e.symm_apply_apply]
  change f y = coordinate k x
  rw [hom_eq_sum f hn y, ← hg_eq, hg]

/-- A common upper bound for the countable obstructions forces all inverse
coordinates to have finite-prefix restrictions on the subgroup containing the basis. -/
lemma contradiction_of_countable_bounds {C : Set (AddSubgroup Seq)}
    (chain : IsChain (· ≤ ·) C)
    (proper : ∀ H ∈ C, H ≠ ⊤ ∧ Nonempty (H ≃+ Seq))
    (bounds : ∀ S : Set Seq, S.Countable → ∃ H ∈ C, S ⊆ (H : Set Seq)) :
    False := by
  classical
  obtain ⟨H, hHC, hHB⟩ := bounds (Set.range basis) (Set.countable_range basis)
  obtain ⟨eH⟩ := (proper H hHC).2
  have : Countable (H →+ ℤ) := by
    have := countable_hom
    apply Function.Injective.countable (f := fun g : H →+ ℤ =>
      g.comp eH.symm.toAddMonoidHom)
    intro f g he
    ext x
    simpa using DFunLike.congr_fun he (eH x)
  let Bad := {h : H →+ ℤ // ∀ n, ∃ y : H, Tail n y.val ∧ h y ≠ 0}
  have : Countable Bad := Subtype.countable
  choose S hS hobs using fun h : Bad => congruence_obstruction h.val h.prop
  obtain ⟨J, hJC, hUnion⟩ := bounds (⋃ h : Bad, S h) (Set.countable_iUnion hS)
  have hUpper : ∃ K ∈ C, H ≤ K ∧ (⋃ h : Bad, S h) ⊆ (K : Set Seq) := by
    rcases chain.total hHC hJC with hHJ | hJH
    · exact ⟨J, hJC, hHJ, hUnion⟩
    · exact ⟨H, hHC, le_rfl, fun x hx => hJH (hUnion hx)⟩
  obtain ⟨K, hKC, hHK, hKU⟩ := hUpper
  obtain ⟨eK⟩ := (proper K hKC).2
  have hb (i : ℕ) : basis i ∈ H := hHB (Set.mem_range_self i)
  apply (proper K hKC).1
  apply eq_top_of_coordinate_lifts K eK (fun i => hHK (hb i))
  intro i
  let g := (coordinate i).comp eK.toAddMonoidHom
  let h := g.comp (AddSubgroup.inclusion hHK)
  have hf : ∃ n, ∀ y : H, Tail n y.val → h y = 0 := by
    by_contra! hc
    let a : Bad := ⟨h, hc⟩
    exact hobs a K hHK (fun x hx => hKU (Set.mem_iUnion.mpr ⟨a, hx⟩)) g rfl
  obtain ⟨R, hR⟩ := exists_extension_of_finite_prefix hb h hf
  refine ⟨R, fun j => ?_⟩
  exact DFunLike.congr_fun hR (⟨basis j, hb j⟩ : H)

/-- A fixed finite coordinate prefix gives a neighborhood in the product topology. -/
lemma prefix_mem_nhds (x : Seq) (n : ℕ) :
    {y : Seq | ∀ i < n, y i = x i} ∈ 𝓝 x := by
  have h : IsOpen ((↑(range n) : Set ℕ).pi (fun i => ({x i} : Set ℤ))) :=
    isOpen_set_pi (range n).finite_toSet fun i _ => isOpen_discrete _
  rw [show {y : Seq | ∀ i < n, y i = x i} =
      (↑(range n) : Set ℕ).pi (fun i => ({x i} : Set ℤ)) by
    ext y
    simp [Set.mem_pi]]
  exact h.mem_nhds (by simp [Set.mem_pi])

lemma exists_prefix_subset_of_mem_nhds {x : Seq} {U : Set Seq} (hU : U ∈ 𝓝 x) :
    ∃ n, ∀ y : Seq, (∀ i < n, y i = x i) → y ∈ U := by
  rw [nhds_pi] at hU
  simp only [nhds_discrete] at hU
  obtain ⟨I, hI, hIU⟩ := (Filter.hasBasis_pi_pure x).mem_iff.mp hU
  obtain ⟨m, hm⟩ := hI.bddAbove
  exact ⟨m + 1, fun y hy => hIU fun i hi => hy i (Nat.lt_succ_of_le (hm hi))⟩

def tailGroup (n : ℕ) : AddSubgroup Seq where
  carrier := {x | Tail n x}
  zero_mem' _ _ := rfl
  add_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  neg_mem' hx i hi := by simp [hx i hi]

def closedImage (f : Seq →+ Seq) (n : ℕ) : AddSubgroup Seq :=
  ((tailGroup n).map f).topologicalClosure

lemma exists_approximation (f : Seq →+ Seq) (n m : ℕ) (x : Seq)
    (hx : x ∈ closedImage f n) :
    ∃ y : Seq, Tail n y ∧ Tail m (x - f y) := by
  change x ∈ (((tailGroup n).map f).topologicalClosure : Set Seq) at hx
  rw [AddSubgroup.topologicalClosure_coe] at hx
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff_nhds.mp hx _ (prefix_mem_nhds x m)
  obtain ⟨y, hy, rfl⟩ := AddSubgroup.mem_map.mp hz'
  exact ⟨y, hy, fun i hi => sub_eq_zero.mpr (hz i hi).symm⟩

/-- If every tail image is dense in a neighborhood of zero, successive corrections
give exact preimages for the closure of the range. -/
lemma range_contains_tail (f : Seq →+ Seq)
    (h : ∀ n, ∃ m, ∀ x : Seq, Tail m x → x ∈ closedImage f n) :
    ∃ m, ∀ x : Seq, Tail m x → x ∈ f.range := by
  classical
  choose m hm using h
  refine ⟨m 0, fun x hx => ?_⟩
  let A (n : ℕ) := closedImage f n
  let b (n : ℕ) := max (m (n + 1)) (n + 1)
  choose correction htail hres using fun (n : ℕ) (r : A n) =>
    exists_approximation f n (b n) r.val r.property
  let r : (n : ℕ) → A n :=
    Nat.rec ⟨x, hm 0 x hx⟩ fun n prev =>
      ⟨prev.val - f (correction n prev),
        hm (n + 1) _ fun i hi => hres n prev i (lt_of_lt_of_le hi (le_max_left _ _))⟩
  let u : ℕ → Seq := fun n => correction n (r n)
  have hr (n : ℕ) : (r (n + 1)).val = (r n).val - f (u n) := rfl
  have hru (n : ℕ) : f (sums u n) = x - (r n).val := by
    induction n with
    | zero => simp [sums, r]
    | succ n ih => rw [sums_succ, map_add, ih, hr]; abel
  refine ⟨series u, ?_⟩
  funext i
  let fi := (coordinate i).comp f
  obtain ⟨k, hk⟩ := hom_finite_prefix fi
  let n := max (i + 1) k
  have hagree (j : ℕ) (hj : j < k) : series u j = sums u n j :=
    series_agrees (fun t => htail t (r t)) (lt_of_lt_of_le hj (le_max_right _ _))
  have hri : (r n).val i = 0 := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    change n = t + 1 at ht
    have hit : i < t + 1 := by
      rw [← ht]
      exact lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_left _ _)
    rw [ht, hr]
    exact hres t (r t) i (lt_of_lt_of_le hit (le_max_right _ _))
  calc
    f (series u) i = f (sums u n) i := hom_eq_on_prefix fi hk hagree
    _ = x i := by rw [hru, Pi.sub_apply, hri, sub_zero]

def closedCoset (f : Seq →+ Seq) (n : ℕ) (a : Seq) : Set Seq :=
  (fun x => x - f a) ⁻¹' (closedImage f n : Set Seq)

lemma isClosed_closedCoset (f : Seq →+ Seq) (n : ℕ) (a : Seq) :
    IsClosed (closedCoset f n a) :=
  ((tailGroup n).map f).isClosed_topologicalClosure.preimage
    (continuous_id.sub continuous_const)

lemma tail_of_coset_interior {f : Seq →+ Seq} {n : ℕ} {a : Seq}
    (h : (interior (closedCoset f n a)).Nonempty) :
    ∃ m, ∀ x : Seq, Tail m x → x ∈ closedImage f n := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨m, hm⟩ := exists_prefix_subset_of_mem_nhds (mem_interior_iff_mem_nhds.mp hy)
  refine ⟨m, fun x hx => ?_⟩
  have hxy : y + x ∈ closedCoset f n a := hm (y + x) fun i hi => by simp [hx i hi]
  have hy' : y ∈ closedCoset f n a := interior_subset hy
  change y + x - f a ∈ closedImage f n at hxy
  change y - f a ∈ closedImage f n at hy'
  have hd := (closedImage f n).sub_mem hxy hy'
  have he : y + x - f a - (y - f a) = x := by abel
  rwa [he] at hd

def pad {n : ℕ} (a : Fin n → ℤ) : Seq := fun i => if hi : i < n then a ⟨i, hi⟩ else 0

lemma mem_closedCoset_of_image (f : Seq →+ Seq) (n : ℕ) (y : Seq) :
    f y ∈ closedCoset f n (pad fun i : Fin n => y i) := by
  change f y - f (pad fun i : Fin n => y i) ∈ closedImage f n
  rw [← map_sub]
  apply ((tailGroup n).map f).le_topologicalClosure
  exact AddSubgroup.mem_map.mpr ⟨_, fun i hi => by simp [pad, hi], rfl⟩

lemma no_tail_of_proper_cover {C : Set (AddSubgroup Seq)}
    (chain : IsChain (· ≤ ·) C) (proper : ∀ H ∈ C, H ≠ ⊤)
    (cover : ∀ x : Seq, ∃ H ∈ C, x ∈ H)
    {H : AddSubgroup Seq} (hH : H ∈ C) (n : ℕ) :
    ¬ (∀ x : Seq, Tail n x → x ∈ H) := by
  intro ht
  have gather (k : ℕ) : ∃ K ∈ C, H ≤ K ∧ ∀ i < k, basis i ∈ K := by
    induction k with
    | zero => exact ⟨H, hH, le_rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      obtain ⟨K, hKC, hHK, hkb⟩ := ih
      obtain ⟨J, hJC, hj⟩ := cover (basis k)
      rcases chain.total hKC hJC with hKJ | hJK
      · refine ⟨J, hJC, hHK.trans hKJ, fun i hi => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl
        · exact hKJ (hkb i hi')
        · exact hj
      · refine ⟨K, hKC, hHK, fun i hi => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl
        · exact hkb i hi'
        · exact hJK hj
  obtain ⟨K, hKC, hHK, hk⟩ := gather n
  apply proper K hKC
  apply (AddSubgroup.eq_top_iff' K).mpr
  intro x
  have hx := K.add_mem (hHK (ht _ (tail_sub_cut n x))) (cut_mem n x hk)
  rwa [sub_add_cancel] at hx

lemma contradiction_of_countable_cover {ι : Type*} [Countable ι]
    {C : Set (AddSubgroup Seq)}
    (chain : IsChain (· ≤ ·) C)
    (proper : ∀ H ∈ C, H ≠ ⊤ ∧ Nonempty (H ≃+ Seq))
    (stage : ι → AddSubgroup Seq)
    (hstage : ∀ j, stage j ∈ C) (cover : ∀ x : Seq, ∃ j, x ∈ stage j) :
    False := by
  classical
  let e (j : ι) : stage j ≃+ Seq := Classical.choice (proper _ (hstage j)).2
  let f (j : ι) : Seq →+ Seq := (stage j).subtype.comp (e j).symm.toAddMonoidHom
  have image_eq (j : ι) (x : Seq) : x ∈ (f j).range ↔ x ∈ stage j := by
    constructor
    · rintro ⟨y, rfl⟩
      exact ((e j).symm y).property
    · intro hx
      exact ⟨e j ⟨x, hx⟩, congrArg Subtype.val ((e j).symm_apply_apply ⟨x, hx⟩)⟩
  have hcover (x : Seq) : ∃ H ∈ C, x ∈ H := by
    obtain ⟨j, hj⟩ := cover x
    exact ⟨stage j, hstage j, hj⟩
  have exists_thin (j : ι) : ∃ n, ¬ ∃ m, ∀ x : Seq, Tail m x → x ∈ closedImage (f j) n := by
    by_contra! hall
    obtain ⟨m, hm⟩ := range_contains_tail (f j) hall
    exact no_tail_of_proper_cover chain (fun H hH => (proper H hH).1)
      hcover (hstage j) m (fun x hx => (image_eq j x).mp (hm x hx))
  choose n hn using exists_thin
  let A (ja : Σ j : ι, Fin (n j) → ℤ) : Set Seq :=
    closedCoset (f ja.1) (n ja.1) (pad ja.2)
  have hc (ja : Σ j : ι, Fin (n j) → ℤ) : IsClosed (A ja) :=
    isClosed_closedCoset _ _ _
  have hu : (⋃ ja, A ja) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨j, hj⟩ := cover x
    obtain ⟨y, rfl⟩ := (image_eq j x).mpr hj
    exact ⟨⟨j, fun i => y i⟩, mem_closedCoset_of_image (f j) (n j) y⟩
  obtain ⟨ja, hja⟩ := nonempty_interior_of_iUnion_of_closed hc hu
  exact hn ja.1 (tail_of_coset_interior hja)

lemma no_cover_chain {C : Set (AddSubgroup Seq)}
    (chain : IsChain (· ≤ ·) C)
    (proper : ∀ H ∈ C, H ≠ ⊤ ∧ Nonempty (H ≃+ Seq))
    (cover : ∀ x : Seq, ∃ H ∈ C, x ∈ H) : False := by
  classical
  by_cases hb : ∀ S : Set Seq, S.Countable → ∃ H ∈ C, S ⊆ (H : Set Seq)
  · exact contradiction_of_countable_bounds chain proper hb
  · obtain ⟨S, hS⟩ := not_forall.mp hb
    obtain ⟨hSc, hUnbounded⟩ := Classical.not_imp.mp hS
    have : Countable S := hSc.to_subtype
    choose stage hstage hmem using fun x : S => cover x.val
    apply contradiction_of_countable_cover chain proper stage hstage
    intro x
    obtain ⟨H, hH, hx⟩ := cover x
    suffices ∃ j : S, H ≤ stage j by
      obtain ⟨j, hj⟩ := this
      exact ⟨j, hj hx⟩
    by_contra hn
    apply hUnbounded
    refine ⟨H, hH, fun y hy => ?_⟩
    let j : S := ⟨y, hy⟩
    exact ((chain.total hH (hstage j)).resolve_left (fun h => hn ⟨j, h⟩)) (hmem j)

end Proof_S_mo_182326

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_182326.main) := by
  rintro ⟨C, chain, proper, cover⟩
  exact Proof_S_mo_182326.no_cover_chain chain proper cover

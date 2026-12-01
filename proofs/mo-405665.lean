import OMAStatements.S_mo_405665
import Mathlib

open CategoryTheory CochainComplex.HomComplex

namespace OMA.S_mo_405665

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {X Y : CochainComplex C ℤ} {n : ℤ}

private theorem precomp_sub_eq_boundary
    (z : Cochain X Y n) (hz : δ n (n + 1) z = 0)
    {f g : X ⟶ X} (h : Homotopy f g) :
    δ (n - 1) n (n.negOnePow • (Cochain.ofHomotopy h).comp z (by omega)) =
      (Cochain.ofHom f).comp z (zero_add n) -
        (Cochain.ofHom g).comp z (zero_add n) := by
  rw [δ_units_smul, δ_comp _ _ _ 0 (n + 1) n (by omega) (by omega) rfl]
  simp [hz, smul_smul]

private theorem postcomp_sub_eq_boundary
    (z : Cochain X Y n) (hz : δ n (n + 1) z = 0)
    {f g : Y ⟶ Y} (h : Homotopy f g) :
    δ (n - 1) n (z.comp (Cochain.ofHomotopy h) (by omega)) =
      z.comp (Cochain.ofHom f) (add_zero n) -
        z.comp (Cochain.ofHom g) (add_zero n) := by
  rw [δ_comp _ _ _ (n + 1) 0 n (by omega) rfl (by omega)]
  simp [hz]

/-- If the two projections are homotopic to identities, compressing a cocycle by the
projections changes it by a coboundary in the full, unbounded Hom complex. -/
theorem compression_sub_eq_boundary
    (p : X ⟶ X) (q : Y ⟶ Y) (hx : Homotopy (𝟙 X) p) (hy : Homotopy (𝟙 Y) q)
    (z : Cochain X Y n) (hz : δ n (n + 1) z = 0) :
    ∃ b : Cochain X Y (n - 1),
      δ (n - 1) n b =
        z - ((Cochain.ofHom p).comp z (zero_add n)).comp (Cochain.ofHom q) (add_zero n) := by
  let w := (Cochain.ofHom p).comp z (zero_add n)
  have hw : δ n (n + 1) w = 0 := by simp [w, hz]
  refine ⟨n.negOnePow • (Cochain.ofHomotopy hx).comp z (by omega) +
    w.comp (Cochain.ofHomotopy hy) (by omega), ?_⟩
  rw [δ_add, precomp_sub_eq_boundary z hz hx, postcomp_sub_eq_boundary w hw hy]
  rw [Cochain.id_comp, Cochain.comp_id]
  change z - w + (w - w.comp (Cochain.ofHom q) (add_zero n)) = _
  abel

end OMA.S_mo_405665

namespace OMA.S_mo_405665

universe u

variable {k : Type u} [Field k]

variable {X Y A B : CochainComplex (ModuleCat.{u} k) ℤ} {n : ℤ}

private def sandwich (f : A ⟶ X) (g : Y ⟶ B) : Cochain X Y n →ₗ[k] Cochain A B n where
  toFun z := ((Cochain.ofHom f).comp z (zero_add n)).comp (Cochain.ofHom g) (add_zero n)
  map_add' z w := by simp
  map_smul' r z := by simp

private theorem δ_sandwich (f : A ⟶ X) (g : Y ⟶ B) (z : Cochain X Y n) (m : ℤ) :
    δ n m (sandwich f g z) = sandwich f g (δ n m z) := by
  simp [sandwich]

private theorem δ_of_zero_differentials (hA : ∀ i j, A.d i j = 0)
    (hB : ∀ i j, B.d i j = 0) (z : Cochain A B n) (m : ℤ) :
    δ n m z = 0 := by
  ext i j hij
  simp [δ, hA, hB]

private theorem sandwich_sandwich
    {A' B' : CochainComplex (ModuleCat.{u} k) ℤ}
    (f : A ⟶ X) (g : Y ⟶ B) (f' : A' ⟶ A) (g' : B ⟶ B') (z : Cochain X Y n) :
    sandwich f' g' (sandwich f g z) = sandwich (f' ≫ f) (g ≫ g') z := by
  ext i j hij
  simp only [sandwich, LinearMap.coe_mk, AddHom.coe_mk,
    Cochain.zero_cochain_comp_v, Cochain.comp_zero_cochain_v,
    Cochain.ofHom_v, HomologicalComplex.comp_f, Category.assoc]

/-- Comparison for the linear internal Hom given deformation retracts onto zero
differential complexes. All cochains in the proof are full products. -/
noncomputable def homologyEquivOfRetracts (sX : A ⟶ X) (rX : X ⟶ A)
    (sY : B ⟶ Y) (rY : Y ⟶ B)
    (hX : sX ≫ rX = 𝟙 A) (hY : sY ≫ rY = 𝟙 B)
    (tX : Homotopy (𝟙 X) (rX ≫ sX)) (tY : Homotopy (𝟙 Y) (rY ≫ sY))
    (hA : ∀ i j, A.d i j = 0) (hB : ∀ i j, B.d i j = 0) (n : ℤ) :
    (linearHomComplex X Y).homology n ≃ₗ[k] Cochain A B n := by
  let H := linearHomComplex X Y
  let S := H.sc' (n - 1) n (n + 1)
  let Z := LinearMap.ker S.g.hom
  let F : Z →ₗ[k] Cochain A B n := (sandwich sX rY).comp Z.subtype
  have surj : Function.Surjective F := by
    intro a
    refine ⟨⟨sandwich rX sY a, ?_⟩, ?_⟩
    · change δ n (n + 1) (sandwich rX sY a) = 0
      rw [δ_sandwich, δ_of_zero_differentials hA hB, map_zero]
    · change sandwich sX rY (sandwich rX sY a) = a
      rw [sandwich_sandwich, hX, hY]
      simp [sandwich]
  have ker_eq : LinearMap.range S.moduleCatToCycles = LinearMap.ker F := by
    ext z
    constructor
    · rintro ⟨b, rfl⟩
      change Cochain X Y (n - 1) at b
      change sandwich sX rY (δ (n - 1) n b) = 0
      rw [← δ_sandwich, δ_of_zero_differentials hA hB]
    · intro hz
      change ↥(LinearMap.ker (δ_hom k X Y n (n + 1))) at z
      change sandwich sX rY z.1 = 0 at hz
      have hcycle : δ n (n + 1) z.1 = 0 := z.property
      obtain ⟨b, hb⟩ :=
        compression_sub_eq_boundary (rX ≫ sX) (rY ≫ sY) tX tY z.1 hcycle
      have heq' : sandwich (rX ≫ sX) (rY ≫ sY) z.1 = 0 := by
        rw [← sandwich_sandwich, hz, map_zero]
      refine ⟨b, Subtype.ext ?_⟩
      change δ (n - 1) n b = z.1
      change δ (n - 1) n b =
        z.1 - sandwich (rX ≫ sX) (rY ≫ sY) z.1 at hb
      simpa [heq'] using hb
  exact (((H.homologyIsoSc' (n - 1) n (n + 1) (by simp) (by simp)) ≪≫
    S.moduleCatHomologyIso).toLinearEquiv.trans
      (Submodule.quotEquivOfEq _ _ ker_eq)).trans (F.quotKerEquivOfSurjective surj)

end OMA.S_mo_405665

namespace OMA.S_mo_405665

universe u

variable {k : Type u} [Field k]

/-- The zero differential complex with the original cohomology spaces. -/
noncomputable def homologyModel (X : CochainComplex (ModuleCat.{u} k) ℤ) :
    CochainComplex (ModuleCat.{u} k) ℤ where
  X i := X.homology i
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

private noncomputable def modelCochainEquiv (X Y : CochainComplex (ModuleCat.{u} k) ℤ) (n : ℤ) :
    Cochain (homologyModel X) (homologyModel Y) n ≃ₗ[k]
      (∀ i : ℤ, (X.homology i) →ₗ[k] (Y.homology (i + n))) where
  toFun z i := (z.v i (i + n) rfl).hom
  invFun f := Cochain.mk (fun i j hij => by
    subst j
    exact ModuleCat.ofHom (f i))
  left_inv z := by
    ext i j hij
    subst j
    simp only [Cochain.mk_v]
    rfl
  right_inv f := by
    funext i
    simp only [Cochain.mk_v]
    rfl
  map_add' z w := by
    funext i
    rfl
  map_smul' r z := by
    funext i
    rfl

/-- The target conclusion follows from the two chosen splittings into cohomology models. -/
theorem main_of_splittings
    (X Y : CochainComplex (ModuleCat.{u} k) ℤ)
    (sX : homologyModel X ⟶ X) (rX : X ⟶ homologyModel X)
    (sY : homologyModel Y ⟶ Y) (rY : Y ⟶ homologyModel Y)
    (hX : sX ≫ rX = 𝟙 _) (hY : sY ≫ rY = 𝟙 _)
    (tX : Homotopy (𝟙 X) (rX ≫ sX)) (tY : Homotopy (𝟙 Y) (rY ≫ sY))
    (n : ℤ) :
    Nonempty (((linearHomComplex X Y).homology n) ≃ₗ[k]
      (∀ i : ℤ, (X.homology i) →ₗ[k] (Y.homology (i + n)))) :=
  ⟨(homologyEquivOfRetracts sX rX sY rY hX hY tX tY
    (fun _ _ => rfl) (fun _ _ => rfl) n).trans (modelCochainEquiv X Y n)⟩

end OMA.S_mo_405665

namespace OMA.S_mo_405665

universe u

variable {k : Type u} [Field k]
variable {V W : Type u} [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]

/-- A linear map admits an inner inverse by splitting its range inclusion and
its surjection onto the range. This applies to each adjacent differential. -/
theorem exists_innerInverse (d : V →ₗ[k] W) :
    ∃ h : W →ₗ[k] V, ∀ x, d (h (d x)) = d x := by
  obtain ⟨s, hs⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  let i := d.range.subtype
  have hi : LinearMap.ker i = ⊥ := d.range.ker_subtype
  refine ⟨s.comp i.leftInverse, fun x => ?_⟩
  have hsplit (a : d.range) : d.rangeRestrict (s a) = a :=
    LinearMap.ext_iff.mp hs a
  change d (s (i.leftInverse (i (d.rangeRestrict x)))) = d x
  rw [LinearMap.leftInverse_apply_of_inj hi]
  exact congrArg Subtype.val (hsplit (d.rangeRestrict x))

end OMA.S_mo_405665

namespace OMA.S_mo_405665

open Limits Preadditive HomologicalComplex

universe u

variable {k : Type u} [Field k]

/-- A cochain complex of vector spaces deformation retracts onto its cohomology
with zero differential, without any boundedness assumption. -/
theorem exists_homologyRetract (K : CochainComplex (ModuleCat.{u} k) ℤ) :
    ∃ (s : homologyModel K ⟶ K) (r : K ⟶ homologyModel K),
      s ≫ r = 𝟙 _ ∧ Nonempty (Homotopy (𝟙 K) (r ≫ s)) := by
  classical
  choose G hG using fun (i j : ℤ) => exists_innerInverse (K.d i j).hom
  let g (i j : ℤ) : K.X i ⟶ K.X j :=
    if (ComplexShape.up ℤ).Rel j i then ModuleCat.ofHom (G j i) else 0
  have g_inner (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel i j) :
      K.d i j ≫ g j i ≫ K.d i j = K.d i j := by
    rw [show g j i = ModuleCat.ofHom (G i j) by exact if_pos hij]
    exact ModuleCat.hom_ext (LinearMap.ext (hG i j))
  have next (i : ℤ) : (ComplexShape.up ℤ).Rel i (i + 1) := by simp
  have prev (i : ℤ) : (ComplexShape.up ℤ).Rel (i - 1) i := by simp
  let A (i : ℤ) : K.X i ⟶ K.X i := prevD i g
  have A_eq (i : ℤ) : A i = g i (i - 1) ≫ K.d (i - 1) i :=
    prevD_eq g (prev i)
  have A_idem (i : ℤ) : A i ≫ A i = A i := by
    simp only [A_eq, Category.assoc, g_inner _ _ (prev i)]
  have A_d (i j : ℤ) : A i ≫ K.d i j = 0 := by
    simp [A_eq]
  -- Project each homotopy value away from the boundaries in its target.
  let h (i j : ℤ) : K.X i ⟶ K.X j := g i j - g i j ≫ A j
  have h_inner (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel i j) :
      K.d i j ≫ h j i ≫ K.d i j = K.d i j := by
    simp only [h, sub_comp, Category.assoc, A_d, comp_zero, sub_zero, g_inner _ _ hij]
  have prev_h (i : ℤ) : prevD i h = A i := by
    rw [prevD_eq h (prev i), A_eq]
    simp only [h, sub_comp, Category.assoc, A_d, comp_zero, sub_zero]
  have next_h_A (i : ℤ) : dNext i h ≫ A i = 0 := by
    rw [dNext_eq h (next i)]
    simp only [Category.assoc, h, sub_comp, A_idem, sub_self, comp_zero]
  let P (i : ℤ) : K.X i ⟶ K.X i := 𝟙 _ - (dNext i h + prevD i h)
  have P_d (i j : ℤ) : P i ≫ K.d i j = 0 := by
    by_cases hij : (ComplexShape.up ℤ).Rel i j
    · simp only [P, sub_comp, add_comp, Category.id_comp, dNext_eq h hij, prev_h,
        Category.assoc, h_inner _ _ hij, A_d, add_zero, sub_self]
    · rw [K.shape i j hij, comp_zero]
  have d_P (i j : ℤ) : K.d i j ≫ P j = 0 := by
    by_cases hij : (ComplexShape.up ℤ).Rel i j
    · simp only [P, comp_sub, comp_add, Category.comp_id, prevD_eq h hij,
        dNext_eq h (next j), d_comp_d_assoc, zero_comp, h_inner _ _ hij, zero_add, sub_self]
    · rw [K.shape i j hij, zero_comp]
  have P_A (i : ℤ) : P i ≫ A i = 0 := by
    simp only [P, sub_comp, add_comp, Category.id_comp, next_h_A, prev_h, A_idem,
      zero_add, sub_self]
  have P_idem (i : ℤ) : P i ≫ P i = P i := by
    change P i ≫ (𝟙 _ - (dNext i h + prevD i h)) = P i
    simp only [comp_sub, comp_add, Category.comp_id, dNext_eq h (next i), ← Category.assoc,
      P_d, zero_comp, prev_h, P_A, add_zero, sub_zero]
  let L (i : ℤ) : K.X i ⟶ K.cycles i := K.liftCycles' (P i) (i + 1) (next i) (P_d i (i + 1))
  have L_i (i : ℤ) : L i ≫ K.iCycles i = P i := by simp [L]
  have d_L (i j : ℤ) : K.d i j ≫ L j = 0 := by
    rw [← cancel_mono (K.iCycles j)]
    simp [L_i, d_P]
  have L_class (i : ℤ) : K.iCycles i ≫ L i ≫ K.homologyπ i = K.homologyπ i := by
    have hcycles :
        K.iCycles i ≫ L i =
          𝟙 _ - (K.iCycles i ≫ h i (i - 1)) ≫ K.toCycles (i - 1) i := by
      rw [← cancel_mono (K.iCycles i)]
      simp only [Category.assoc, L_i, P, dNext_eq h (next i), prevD_eq h (prev i),
        comp_sub, comp_add, sub_comp, Category.id_comp, Category.comp_id,
        iCycles_d_assoc, zero_comp, zero_add, toCycles_i]
    rw [← Category.assoc, hcycles]
    simp [sub_comp]
  have prep (i : ℤ) : K.toCycles (i - 1) i ≫ (K.iCycles i ≫ L i) = 0 := by
    rw [← Category.assoc, K.toCycles_i, d_L]
  let sc (i : ℤ) : K.homology i ⟶ K.cycles i :=
    (CokernelCofork.IsColimit.desc' (K.homologyIsCokernel (i - 1) i ((ComplexShape.up ℤ).prev_eq' (prev i)))
      (K.iCycles i ≫ L i) (prep i)).1
  have sc_fac (i : ℤ) : K.homologyπ i ≫ sc i = K.iCycles i ≫ L i :=
    (CokernelCofork.IsColimit.desc' (K.homologyIsCokernel (i - 1) i ((ComplexShape.up ℤ).prev_eq' (prev i)))
      (K.iCycles i ≫ L i) (prep i)).2
  let s : homologyModel K ⟶ K :=
    { f := fun i => sc i ≫ K.iCycles i
      comm' := by
        intro i j _
        change sc i ≫ K.iCycles i ≫ K.d i j = 0 ≫ (sc j ≫ K.iCycles j)
        simp }
  let r : K ⟶ homologyModel K :=
    { f := fun i => L i ≫ K.homologyπ i
      comm' := by
        intro i j _
        change (L i ≫ K.homologyπ i) ≫ 0 = K.d i j ≫ L j ≫ K.homologyπ j
        simp [← Category.assoc, d_L] }
  have sc_class (i : ℤ) : sc i ≫ K.homologyπ i = 𝟙 _ := by
    rw [← cancel_epi (K.homologyπ i), ← Category.assoc, sc_fac, Category.assoc, L_class,
      Category.comp_id]
  have sr : s ≫ r = 𝟙 _ := by
    apply HomologicalComplex.Hom.ext
    funext i
    change (sc i ≫ K.iCycles i) ≫ (L i ≫ K.homologyπ i) = 𝟙 _
    simp only [Category.assoc, L_class, sc_class]
  have rs (i : ℤ) : (r ≫ s).f i = P i := by
    change (L i ≫ K.homologyπ i) ≫ (sc i ≫ K.iCycles i) = P i
    calc
      _ = L i ≫ (K.homologyπ i ≫ sc i) ≫ K.iCycles i := by simp [Category.assoc]
      _ = P i ≫ P i := by
        rw [sc_fac]
        calc
          _ = (L i ≫ K.iCycles i) ≫ (L i ≫ K.iCycles i) := by simp [Category.assoc]
          _ = _ := by rw [L_i]
      _ = P i := P_idem i
  refine ⟨s, r, sr, ⟨{ hom := h, zero := ?_, comm := ?_ }⟩⟩
  · intro i j hij
    simp only [h, g, if_neg hij, zero_comp, sub_zero]
  · intro i
    rw [rs]
    change 𝟙 _ = dNext i h + prevD i h +
      (𝟙 _ - (dNext i h + prevD i h))
    abel

end OMA.S_mo_405665

/-- The linear Künneth formula for the full internal Hom of vector-space complexes. -/
theorem OMA.solution : type_of% @OMA.S_mo_405665.main := by
  intro k _ X Y n
  obtain ⟨sX, rX, hX, ⟨tX⟩⟩ := OMA.S_mo_405665.exists_homologyRetract X
  obtain ⟨sY, rY, hY, ⟨tY⟩⟩ := OMA.S_mo_405665.exists_homologyRetract Y
  exact OMA.S_mo_405665.main_of_splittings X Y sX rX sY rY hX hY tX tY n

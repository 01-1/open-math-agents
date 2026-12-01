import OMAStatements.S_mo_326200

namespace OMA.S_mo_326200

open MvPolynomial Matrix
open scoped BigOperators

-- The four exponents of each quintic monomial, packed as base-six digits.
private def monomialCodes : List ℕ :=
  [5, 10, 40, 220, 15, 45, 225, 75,
   255, 435, 20, 50, 230, 80, 260, 440,
   110, 290, 470, 650, 25, 55, 235, 85,
   265, 445, 115, 295, 475, 655, 145, 325,
   505, 685, 865, 30, 60, 240, 90, 270,
   450, 120, 300, 480, 660, 150, 330, 510,
   690, 870, 180, 360, 540, 720, 900, 1080]

private def exponent (j : Fin 56) (k : Fin 4) : ℕ :=
  monomialCodes[j.val]?.getD 0 / 6 ^ k.val % 6

-- The three affine coordinates of each test point, packed as base-three digits.
private def pointCodes : List ℕ :=
  [14, 23, 10, 20, 15, 6, 3, 19,
   13, 24, 25, 2, 4, 9, 12]

private def coordinate (i : Fin 15) (k : Fin 3) : ℕ :=
  pointCodes[i.val]?.getD 0 / 3 ^ k.val % 3

-- Each row of the inverse over ZMod 7 is packed as base-seven digits.
private def inverseCodes : List ℕ :=
  [177139059513455241203348309867435477289597145953,
   27200772310509316697863096616360558599737719264,
   91367954994115945280366305316341624515657838963,
   202118448983648477593936861711859452293220109142,
   22810113632954181650350232944575766756999977279,
   48396345799127173067659843556469736165382515535,
   189234948395597803639783270987259402781126926015,
   201442236834445605879532597309860105944199148554,
   42034981868608516835458689521835778342496694962,
   164802048300564417469815162393319468948021939555,
   198633524122690021996572985694625836172989203124,
   192520667583817027530371806158786711976696768737,
   206569982879676565321777840615125512887397404757,
   48792258986610279968138291274923791903407352401,
   45554088680736541236438953549427084944977204417,
   16244580589153231851339481429574053700788147157,
   81132617214268344133408197603837564579427195298,
   132679643998060402171768561210919685665164048843,
   171906183380312576379710020296985247914619714497,
   153759429319569144853373184514712450537475516736,
   198674588513087257492887527589955821919336182858,
   115052386343663577121221026579683032604725412422,
   159210565368737441203167942812671582492454939698,
   71421782240760689123516947159435881813803298850,
   204018065380423889659886434772635310986998247151,
   146325786600772695084062189277034658495830739665,
   70381690274134748775521297165100768081570139094,
   173993680101825182616161403681706989669993852084,
   73026919038055876631233946596699547352476397993,
   189277849896576173819765771076833906021895813567,
   148184805522814610720464685864407916453416556899,
   63870039612616071458732856916286979163878083937,
   77861010968093544219716408441744547706784809952,
   119795645804638410409174594150563251196346411600,
   97815385945191754876827062209559670084290621487,
   115912577106778356717487660333019165496653574829,
   155380659263405853106708280225834322167338842130,
   50208913786206259952822966566047467618942772693,
   76103384412466087683110759223160571042625724743,
   120988183145006775259218291828818608353382752393,
   26382413128387267367622735817460364356833989943,
   82707571634172894455220344649903642661148392799,
   170117671126501570942517062943156384959734141250,
   28132877954089791363624434327295482575632453942,
   43764823611291774418304921283458557534671506001,
   112639364231230131829756519990789295347417627501,
   90711625641235723374575612912458623215272614751,
   159195431213865701242436000517109385265245109647,
   31604275213117800574251358136970626882855634,
   76692054635631811967679715250170094170011672293,
   36352400437513268052252170595051660327765714765,
   56792444602705782053229624382644166908876304356,
   157415453333598582504095563088682815423529194785,
   198770253842399143750347631209595416419806291773,
   76721535129520788538052177310641593125535410849,
   1697107741350237199822264084866522]


private def inverseDigit (i j : Fin 56) : ℕ :=
  inverseCodes[i.val]?.getD 0 / 7 ^ j.val % 7

private def inverseMatrix : Matrix (Fin 56) (Fin 56) (ZMod 7) :=
  fun i j => inverseDigit i j

/-- Evaluation of the specified first derivative of a degree-five monomial. -/
private def derivativeEntry {R : Type*} [CommSemiring R]
    (p : Fin 4 → R) (b : Fin 4) (j : Fin 56) : R :=
  (exponent j b : R) * ∏ k : Fin 4, p k ^ (exponent j k - if b = k then 1 else 0)

private def pointIndex (i : Fin 56) : Fin 15 :=
  (Fin.divNat (m := 14) (n := 4) i).castSucc

private def partialIndex (i : Fin 56) : Fin 4 :=
  Fin.modNat (m := 14) i

/-- The square matrix for the four derivatives at each of the first 14 points. -/
private def gradientMatrix {R : Type*} [CommSemiring R]
    (p : Fin 15 → Fin 4 → R) : Matrix (Fin 56) (Fin 56) R :=
  fun i j => derivativeEntry (p (pointIndex i)) (partialIndex i) j

private def sample (R : Type*) [CommSemiring R] (i : Fin 15) (k : Fin 3) : R :=
  coordinate i k

private def sampleMatrix (R : Type*) [CommSemiring R] : Matrix (Fin 56) (Fin 56) R :=
  gradientMatrix (fun i => Fin.cons 1 (sample R i))

private theorem map_gradientMatrix {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (p : Fin 15 → Fin 4 → R) :
    f.mapMatrix (gradientMatrix p) = gradientMatrix (fun a b => f (p a b)) := by
  ext i j
  change f (gradientMatrix p i j) = gradientMatrix (fun a b => f (p a b)) i j
  simp [gradientMatrix, derivativeEntry, map_prod]

private theorem map_sampleMatrix {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) :
    f.mapMatrix (sampleMatrix R) = sampleMatrix S := by
  unfold sampleMatrix
  rw [map_gradientMatrix]
  congr 1
  funext a b
  refine Fin.cases ?_ (fun k => ?_) b <;> simp [sample]

private theorem sample_distinct_nat :
    ∀ i j : Fin 15, coordinate i 0 = coordinate j 0 → coordinate i 1 = coordinate j 1 →
      coordinate i 2 = coordinate j 2 → i = j := by decide

private theorem sample_injective : Function.Injective (sample ℂ) := by
  intro i j hij
  apply sample_distinct_nat i j
  · exact Nat.cast_inj.mp (congrFun hij 0)
  · exact Nat.cast_inj.mp (congrFun hij 1)
  · exact Nat.cast_inj.mp (congrFun hij 2)

-- Compute the dot products in ℕ and reduce modulo seven once per entry.
private abbrev InverseEntryCheck (i j : Fin 56) : Prop :=
  (∑ k : Fin 56, sampleMatrix ℕ i k * inverseDigit k j) % 7 = if i = j then 1 else 0

-- Check seven rows at a time to bound the memory used by kernel reduction.
private def checkInverseBlock (block : Fin 8) : Bool :=
  (List.finRange 7).all fun offset =>
    (List.finRange 56).all fun j => decide (InverseEntryCheck (finProdFinEquiv (block, offset)) j)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2048 in
private theorem inverseBlock0 : checkInverseBlock 0 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2048 in
private theorem inverseBlock1 : checkInverseBlock 1 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2048 in
private theorem inverseBlock2 : checkInverseBlock 2 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2048 in
private theorem inverseBlock3 : checkInverseBlock 3 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2048 in
private theorem inverseBlock4 : checkInverseBlock 4 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2048 in
private theorem inverseBlock5 : checkInverseBlock 5 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2048 in
private theorem inverseBlock6 : checkInverseBlock 6 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2048 in
private theorem inverseBlock7 : checkInverseBlock 7 = true := by decide +kernel

private theorem inverse_entries_nat (i j : Fin 56) : InverseEntryCheck i j := by
  have h (block : Fin 8) : checkInverseBlock block = true := by
    fin_cases block
    · exact inverseBlock0
    · exact inverseBlock1
    · exact inverseBlock2
    · exact inverseBlock3
    · exact inverseBlock4
    · exact inverseBlock5
    · exact inverseBlock6
    · exact inverseBlock7
  obtain ⟨⟨block, offset⟩, rfl⟩ := (finProdFinEquiv (m := 8) (n := 7)).surjective i
  unfold checkInverseBlock at h
  have hrow := (List.all_eq_true.mp (h block)) offset (List.mem_finRange offset)
  exact of_decide_eq_true ((List.all_eq_true.mp hrow) j (List.mem_finRange j))

private theorem inverse_entries (i j : Fin 56) :
    (∑ k : Fin 56, sampleMatrix (ZMod 7) i k * inverseMatrix k j) =
      if i = j then 1 else 0 := by
  have h := inverse_entries_nat i j
  unfold InverseEntryCheck at h
  have hc := congrArg (fun n : ℕ => (n : ZMod 7)) h
  rw [ZMod.natCast_mod, Nat.cast_sum] at hc
  have hEntry (k : Fin 56) : (sampleMatrix ℕ i k : ZMod 7) = sampleMatrix (ZMod 7) i k :=
    congrFun (congrFun (map_sampleMatrix (Nat.castRingHom (ZMod 7))) i) k
  simpa only [Nat.cast_mul, hEntry, inverseMatrix, apply_ite, Nat.cast_zero, Nat.cast_one] using hc

private theorem sample_det_mod_seven : (sampleMatrix (ZMod 7)).det ≠ 0 := by
  have h : sampleMatrix (ZMod 7) * inverseMatrix = 1 := by
    ext i j
    simpa only [Matrix.mul_apply, Matrix.one_apply] using inverse_entries i j
  intro hz
  have hdet := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one, hz, zero_mul] at hdet
  exact (by decide : (0 : ZMod 7) ≠ 1) hdet

private theorem sample_det_complex : (sampleMatrix ℂ).det ≠ 0 := by
  have h (R : Type) [CommRing R] :
      Int.castRingHom R (sampleMatrix ℤ).det = (sampleMatrix R).det := by
    rw [RingHom.map_det, map_sampleMatrix]
  intro hz
  have hzInt : (sampleMatrix ℤ).det = 0 := by
    apply Int.cast_injective (α := ℂ)
    change Int.castRingHom ℂ (sampleMatrix ℤ).det = Int.castRingHom ℂ 0
    rw [h ℂ, map_zero, hz]
  apply sample_det_mod_seven
  rw [← h (ZMod 7), hzInt, map_zero]

private noncomputable def powers (j : Fin 56) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (exponent j)

private theorem powers_apply (j : Fin 56) (k : Fin 4) : powers j k = exponent j k :=
  rfl

private theorem exponents_unique :
    ∀ i j : Fin 56, exponent i 0 = exponent j 0 → exponent i 1 = exponent j 1 →
      exponent i 2 = exponent j 2 → exponent i 3 = exponent j 3 → i = j := by decide

private theorem powers_injective : Function.Injective powers := by
  intro i j h
  have he (k : Fin 4) : exponent i k = exponent j k := by
    simpa only [powers_apply] using DFunLike.congr_fun h k
  exact exponents_unique i j (he 0) (he 1) (he 2) (he 3)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem exponents_cover :
    ∀ a b c d : Fin 6, a.val + b.val + c.val + d.val = 5 →
      ∃ j : Fin 56, exponent j 0 = a.val ∧ exponent j 1 = b.val ∧
        exponent j 2 = c.val ∧ exponent j 3 = d.val := by decide +kernel

private theorem powers_cover (e : Fin 4 →₀ ℕ) (he : e.degree = 5) :
    ∃ j, powers j = e := by
  have hsum := (Finsupp.degree_eq_sum e).symm.trans he
  have bound (k : Fin 4) : e k < 6 := by
    have hle := Finset.single_le_sum
      (f := fun k => e k) (fun i _ => Nat.zero_le (e i)) (Finset.mem_univ k)
    omega
  have htotal : e 0 + e 1 + e 2 + e 3 = 5 := by
    simpa [Fin.sum_univ_four, add_assoc] using hsum
  obtain ⟨j, ha, hb, hc, hd⟩ := exponents_cover ⟨e 0, bound 0⟩ ⟨e 1, bound 1⟩
    ⟨e 2, bound 2⟩ ⟨e 3, bound 3⟩ htotal
  refine ⟨j, Finsupp.ext fun k => ?_⟩
  rw [powers_apply]
  fin_cases k
  · exact ha
  · exact hb
  · exact hc
  · exact hd

private theorem quintic_expansion (F : MvPolynomial (Fin 4) ℂ) (hF : F.IsHomogeneous 5) :
    F = ∑ j : Fin 56, monomial (powers j) (F.coeff (powers j)) := by
  classical
  calc
    F = ∑ e ∈ F.support, monomial e (F.coeff e) := F.as_sum
    _ = ∑ e ∈ Finset.univ.image powers, monomial e (F.coeff e) := by
      apply Finset.sum_subset
      · intro e he
        obtain ⟨j, hj⟩ := powers_cover e (hF.degree_eq_sum_deg_support he).symm
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
      · intro e _ he
        rw [MvPolynomial.notMem_support_iff.mp he, monomial_zero]
    _ = ∑ j : Fin 56, monomial (powers j) (F.coeff (powers j)) :=
      Finset.sum_image (fun _ _ _ _ h => powers_injective h)

private theorem eval_derivative_monomial (p : Fin 4 → ℂ) (b : Fin 4) (j : Fin 56)
    (c : ℂ) :
    eval p (pderiv b (monomial (powers j) c)) = derivativeEntry p b j * c := by
  rw [pderiv_monomial, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [derivativeEntry, Finsupp.tsub_apply, Finsupp.single_apply, powers_apply]
  ring

private theorem eq_zero_of_gradient (q : Fin 15 → Fin 3 → ℂ)
    (hdet : (gradientMatrix (fun a => chartPoint (q a))).det ≠ 0)
    (F : MvPolynomial (Fin 4) ℂ) (hF : F.IsHomogeneous 5)
    (hgrad : ∀ a b, eval (chartPoint (q a)) (pderiv b F) = 0) : F = 0 := by
  let c : Fin 56 → ℂ := fun j => F.coeff (powers j)
  have hmul : gradientMatrix (fun a => chartPoint (q a)) *ᵥ c = 0 := by
    funext i
    have hi := (congrArg (fun P => eval (chartPoint (q (pointIndex i)))
      (pderiv (partialIndex i) P)) (quintic_expansion F hF)).symm.trans
      (hgrad (pointIndex i) (partialIndex i))
    simpa only [map_sum, eval_derivative_monomial, Matrix.mulVec, dotProduct,
      gradientMatrix, Pi.zero_apply, c] using hi
  have hc : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
  calc
    F = ∑ j : Fin 56, monomial (powers j) (c j) := quintic_expansion F hF
    _ = 0 := by simp [hc]

private noncomputable def symbolicMatrix :
    Matrix (Fin 56) (Fin 56) (MvPolynomial (Fin 15 × Fin 3) ℂ) :=
  gradientMatrix (fun a => Fin.cons 1 (fun k => X (a, k)))

private theorem eval_symbolic_det (q : Fin 15 → Fin 3 → ℂ) :
    eval (fun ij => q ij.1 ij.2) symbolicMatrix.det =
      (gradientMatrix (fun a => chartPoint (q a))).det := by
  rw [RingHom.map_det, symbolicMatrix, map_gradientMatrix]
  congr 2
  funext a b
  refine Fin.cases ?_ (fun k => ?_) b <;> simp [chartPoint]

end OMA.S_mo_326200

open OMA.S_mo_326200 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_326200.main := by
  refine ⟨symbolicMatrix.det, ⟨sample ℂ, sample_injective, ?_⟩, ?_⟩
  · rw [eval_symbolic_det]
    exact sample_det_complex
  · intro q _ hq F hF hsing
    rw [eval_symbolic_det] at hq
    exact eq_zero_of_gradient q hq F hF (fun a b => (hsing a).2 b)

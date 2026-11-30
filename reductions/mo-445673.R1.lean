import OMAStatements.S_mo_445673
import Mathlib

/-!
# Finite-field factorization criteria for the symmetric Pascal matrix

The source asks whether its characteristic polynomial, with a factor X removed
when singular, is irreducible and has full symmetric Galois group. H1 and H2
ask for witnesses over finite fields, without computing a splitting field.
H3 is the classical Frobenius factorization theorem (J. S. Milne, Fields and
Galois Theory, Theorem 4.28, https://www.jmilne.org/math/CourseNotes/FT.pdf).
In a squarefree reduction the distinct modular factors give the cycle lengths
of a Galois element. Lean's cycleType omits the fixed points.

For example, n = 51 has degree 52. The degrees at primes 11, 13, 23 are
[5,7,40], [1,4,22,25], [1,13,38], excluding every proper rational factor
degree up to 26. Prime 37 gives [1,3,7,10,31] and 43 gives [1,2,49].
The numerical illustration is independent of the proof below.

Source: https://mathoverflow.net/questions/445673 (Mare).
-/
-- Credit: @masmt555

namespace OMA.R_mo_445673_R1
open Equiv MulAction Polynomial
open scoped Polynomial Classical Pointwise
noncomputable section


theorem small_action {G T : Type*} [Group G] [MulAction G T] [Finite T]
    {p : ℕ} (hp : p.Prime) (hn : Nat.card T < p) (g : G) (pow1 : g^p=1) :
    ∀ t : T, g • t = t := by
  let u := MulAction.toPermHom G T g
  have up : u^p=1 := by change (MulAction.toPermHom G T g)^p=1; rw [←map_pow,pow1,map_one]
  have od := orderOf_dvd_of_pow_eq_one up
  have fac : orderOf u ∣ (Nat.card T).factorial := by simpa only [←Nat.card_perm] using orderOf_dvd_natCard u
  have ue : u=1 := by
    rcases (Nat.dvd_prime hp).mp od with e|e
    · exact orderOf_eq_one_iff.mp e
    · rw [e] at fac
      exact (hn.not_ge ((Nat.Prime.dvd_factorial hp).mp fac)).elim
  intro t
  exact congrArg (fun v : Perm T => v t) ue

theorem primitive_of_large_prime {T : Type*} [Finite T] (G : Subgroup (Perm T))
    [IsPretransitive G T] {p : ℕ} (hp : p.Prime) (large : Nat.card T < 2*p)
    (s : G) (sp : orderOf s=p) : IsPreprimitive G T := by
  classical
  have power : s^p=1 := by rw [←sp,pow_orderOf_eq_one]
  refine ⟨fun {B} hB => ?_⟩
  rcases B.subsingleton_or_nontrivial with small|many
  · exact Or.inl small
  right
  by_contra notall
  obtain ⟨b,hb⟩ := many.nonempty
  have cardEq := hB.ncard_block_mul_ncard_orbit_eq many.nonempty
  have B2 := (Set.one_lt_ncard).mpr many
  have Bsmall : B.ncard < p := by
    by_contra! high
    exact notall (hB.eq_univ_of_card_lt (by omega))
  have Osm : Nat.card (orbit G B) < p := by
    change (orbit G B).ncard < p
    nlinarith [Nat.mul_le_mul_right (orbit G B).ncard (show 2 ≤ B.ncard by omega)]
  have fixed := small_action (T:=orbit G B) hp Osm s power
  have e : s=1 := by
    apply Subtype.ext
    apply Equiv.Perm.ext
    intro t
    obtain ⟨k,hk⟩ := exists_smul_eq G b t
    let C : Set T := k • B
    have mem : C ∈ orbit G B := ⟨k,rfl⟩
    have stable : s • C = C := congrArg Subtype.val (fixed ⟨C,mem⟩)
    let h : stabilizer G C := ⟨s,stable⟩
    have hp' : h^p=1 := Subtype.ext power
    have cs : Nat.card C < p := by change (k • B).ncard < p; simpa using Bsmall
    have tC : t ∈ C := hk ▸ Set.smul_mem_smul_set hb
    exact congrArg Subtype.val (small_action hp cs h hp' ⟨t,tC⟩)
  rw [e,orderOf_one] at sp
  exact hp.ne_one sp.symm

theorem symmetric {f : ℚ[X]} (irr : Irreducible f)
    (large : ∃ p : ℕ, p.Prime ∧ f.natDegree < 2*p ∧ p ∣ Nat.card f.Gal)
    (swap : letI : Fact ((f.map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits) := ⟨IsAlgClosed.splits _⟩
      ∃ s : f.Gal, (Gal.galActionHom f (AlgebraicClosure ℚ) s).IsSwap) : Nat.card f.Gal = f.natDegree.factorial := by
  classical
  let : Fact ((f.map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits) := ⟨IsAlgClosed.splits _⟩
  let V := f.rootSet (AlgebraicClosure ℚ)
  let act := Gal.galActionHom f (AlgebraicClosure ℚ)
  let G := act.range
  have eqcard : Nat.card V = f.natDegree := by
    rw [Nat.card_eq_fintype_card]
    exact card_rootSet_eq_natDegree irr.separable (IsAlgClosed.splits _)
  have e : f.Gal ≃* G := MonoidHom.ofInjective (Gal.galActionHom_injective f _)
  let : IsPretransitive f.Gal V := Gal.galAction_isPretransitive f _ irr
  let : IsPretransitive G V := ⟨fun x y => by
    obtain ⟨q,h⟩ := exists_smul_eq f.Gal x y
    exact ⟨⟨act q,⟨q,rfl⟩⟩,h⟩⟩
  obtain ⟨p,prime,high,dv⟩ := large
  let : Fact p.Prime := ⟨prime⟩
  obtain ⟨σ,order⟩ := exists_prime_orderOf_dvd_card' p dv
  have pG := primitive_of_large_prime G prime (eqcard ▸ high) (e σ) (by simpa using order)
  obtain ⟨τ,t⟩ := swap
  have top : G=⊤ := Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem pG (act τ) t ⟨τ,rfl⟩
  calc Nat.card f.Gal = Nat.card G := Nat.card_congr e.toEquiv
       _ = Nat.card (Perm V) := by rw [top]; exact Nat.card_congr Subgroup.topEquiv.toEquiv
       _ = f.natDegree.factorial := by rw [Nat.card_perm,eqcard]

theorem gauss_sieve {f : ℤ[X]} (mon : f.Monic) (hn : f ≠ 1)
    (exclude : ∀ k, 0<k → 2*k ≤ f.natDegree → ∃ p : ℕ, p.Prime ∧ (∀ a : (ZMod p)[X], a.Monic → a.natDegree = k → ¬ a ∣ f.map (Int.castRingHom (ZMod p)))) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast mon.isPrimitive).mp
  rw [mon.irreducible_iff_lt_natDegree_lt hn]
  intro a ha range div
  obtain ⟨lo,hi⟩ := Finset.mem_Ioc.mp range
  obtain ⟨p,prime,forbid⟩ := exclude a.natDegree lo (by omega)
  let : Fact p.Prime := ⟨prime⟩
  let r := Int.castRingHom (ZMod p)
  exact forbid (a.map r) (ha.map _) (ha.natDegree_map _) (Polynomial.map_dvd r div)

theorem isolate_swap {α : Type*} [Fintype α] [DecidableEq α] (s : Perm α)
    (t : Multiset ℕ) (type : s.cycleType = 2 ::ₘ t) (odd : ∀ n∈t, Odd n) :
    (s^t.prod).IsSwap := by
  have m : 2 ∈ s.cycleType := by simp [type]
  rw [Perm.cycleType_def, Multiset.mem_map] at m
  obtain ⟨c,mc,hc⟩ := m
  change c.support.card=2 at hc
  have swap := Perm.card_support_eq_two.mp hc
  let g := s*c⁻¹
  have ds : g.Disjoint c := Perm.disjoint_mul_inv_of_mem_cycleFactorsFinset mc
  have prod : g*c=s := by simp [g]
  have tail : g.cycleType=t := by
    have E := ds.cycleType_mul
    rw [prod,type,Perm.isSwap_iff_cycleType.mp swap] at E
    simpa only [Multiset.singleton_add, Multiset.add_comm _ ({2}:Multiset ℕ), Multiset.cons_inj_right] using E.symm
  have kills : g^t.prod=1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [←Perm.lcm_cycleType,tail,Multiset.lcm_dvd]
    intro k h
    exact Multiset.dvd_prod h
  have O : Odd t.prod := by
    clear type tail kills
    induction t using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      rw [Multiset.prod_cons]
      exact (odd a (by simp)).mul (ih (fun j hj => odd j (by simp [hj])))
  have pass : c^t.prod=c := by
    obtain ⟨v,hv⟩ := O
    rw [hv,pow_succ,pow_mul,show c^2=1 by rw [←swap.orderOf,pow_orderOf_eq_one],one_pow,one_mul]
  rw [←prod,ds.commute.mul_pow,kills,one_mul,pass]
  exact swap

theorem reduce_one (P Q : ℤ[X]) (hQ : Q = if P.coeff 0 = 0 then P /ₘ X else P)
    (pat : ℤ[X] → Multiset ℕ → Prop) (mon : P.Monic) (deg : 3≤P.natDegree)
    (localH : ∀ k, 0<k → 2*k≤Q.natDegree → ∃ p, p.Prime ∧ (∀ a : (ZMod p)[X], a.Monic → a.natDegree = k → ¬ a ∣ Q.map (Int.castRingHom (ZMod p))))
    (shapes : (Q.natDegree.Prime ∨ ∃ (r : ℕ) (ts : Multiset ℕ), r.Prime ∧ Q.natDegree < 2*r ∧
      r ∈ ts ∧ pat Q ts) ∧ (∃ t, (∀ j ∈ t, Odd j) ∧ pat Q (2 ::ₘ t)))
    (lift : ∀ ds, pat Q ds →
    let g := Q.map (Int.castRingHom ℚ)
    letI : Fact ((g.map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits) := ⟨IsAlgClosed.splits _⟩
    ∃ s : g.Gal, (Gal.galActionHom g (AlgebraicClosure ℚ) s).cycleType = ds) :
    let f := P.map (Int.castRingHom ℚ)
    (Irreducible f ∨ (X ∣ f ∧ Irreducible (f /ₘ X))) ∧
      (Irreducible f → Nat.card f.Gal=f.natDegree.factorial) ∧
      (X ∣ f → Irreducible (f /ₘ X) → Nat.card (f /ₘ X).Gal=(f /ₘ X).natDegree.factorial) := by
  let q := Q.map (Int.castRingHom ℚ)
  let f := P.map (Int.castRingHom ℚ)
  have m : Q.Monic := by
    rw [hQ]
    split_ifs with h
    · obtain ⟨u,e⟩ := X_dvd_iff.mpr h
      rw [e,mul_divByMonic_cancel_left _ monic_X]
      exact monic_X.of_mul_monic_left (e ▸ mon)
    · exact mon
  have d : 2≤Q.natDegree := by
    rw [hQ]
    split_ifs
    · rw [natDegree_divByMonic _ monic_X,natDegree_X]; omega
    · omega
  have neq : Q ≠ 1 := by intro e; simp [e] at d
  have irr : Irreducible q := gauss_sieve m neq localH
  have same : q.natDegree=Q.natDegree := m.natDegree_map _
  have sym : Nat.card q.Gal=q.natDegree.factorial := by
    let : Fact ((q.map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits) := ⟨IsAlgClosed.splits _⟩
    apply symmetric irr
    · rcases shapes.1 with pr|⟨r,ts,pr,big,mem,pat⟩
      · rw [←same] at pr
        exact ⟨_,pr,by have := pr.two_le; omega,Gal.prime_degree_dvd_card irr pr⟩
      · obtain ⟨s,es⟩ := lift _ pat
        have hd := Perm.dvd_of_mem_cycleType (es ▸ mem)
        have od := orderOf_map_dvd (Gal.galActionHom q (AlgebraicClosure ℚ)) s
        exact ⟨r,pr,same ▸ big,hd.trans (od.trans (orderOf_dvd_natCard s))⟩
    · obtain ⟨t,odd,pat⟩ := shapes.2
      obtain ⟨s,h⟩ := lift _ pat
      exact ⟨s^t.prod,by rw [map_pow]; exact isolate_swap _ _ h odd⟩
  have xiff : (X:ℚ[X]) ∣ f ↔ P.coeff 0=0 := by simp [f,X_dvd_iff,coeff_map]
  by_cases z : P.coeff 0=0
  · have eqQ : q=f /ₘ X := by simp [q,f,hQ,z,map_divByMonic _ monic_X]
    rw [eqQ] at irr sym
    refine ⟨Or.inr ⟨xiff.mpr z,irr⟩,?_,fun _ _ => sym⟩
    intro irrF
    obtain ⟨g,eq⟩ := xiff.mpr z
    rcases irrF.isUnit_or_isUnit eq with u|u
    · exact (not_isUnit_X u).elim
    · have dn := natDegree_eq_zero_of_isUnit u
      have de := mon.natDegree_map (Int.castRingHom ℚ)
      change f.natDegree=P.natDegree at de
      rw [eq,natDegree_X_mul u.ne_zero,dn] at de
      omega
  · have eqQ : q=f := by simp [q,f,hQ,z]
    rw [eqQ] at irr sym
    exact ⟨Or.inl irr,fun _ => sym,fun h => (z (xiff.mp h)).elim⟩

/-- Gauss factor-degree exclusions at primes which may depend on the candidate degree. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n →
  let P := Matrix.charpoly (fun i j : Fin (n+1) => (i.val.choose j.val : ℤ) + (j.val.choose i.val : ℤ))
  let Q := if P.coeff 0 = 0 then P /ₘ X else P
  ∀ k, 0 < k → 2*k ≤ Q.natDegree → ∃ p : ℕ, p.Prime ∧ (∀ a : (ZMod p)[X], a.Monic → a.natDegree = k → ¬ a ∣ Q.map (Int.castRingHom (ZMod p)))

/-- Squarefree factorization patterns giving primitivity and a transposition. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n →
  let P := Matrix.charpoly (fun i j : Fin (n+1) => (i.val.choose j.val : ℤ) + (j.val.choose i.val : ℤ))
  let Q := if P.coeff 0 = 0 then P /ₘ X else P
  let pat := fun (A : ℤ[X]) (ds : Multiset ℕ) =>
    ∃ p : ℕ, p.Prime ∧ ∃ L : List ((ZMod p)[X]), L.Nodup ∧
      (∀ a ∈ L, a.Monic ∧ Irreducible a) ∧ A.map (Int.castRingHom (ZMod p)) = L.prod ∧
      ds = ((L.map Polynomial.natDegree : Multiset ℕ).filter (fun d => 1 < d))
  (Q.natDegree.Prime ∨ ∃ (r : ℕ) (ts : Multiset ℕ), r.Prime ∧ Q.natDegree < 2*r ∧
      r ∈ ts ∧ pat Q ts) ∧ (∃ t, (∀ j ∈ t, Odd j) ∧ pat Q (2 ::ₘ t))

/-- Frobenius realizes a squarefree modular factorization pattern on the characteristic-zero roots. -/
def H3 : Prop := ∀ Q : ℤ[X], Q.Monic →
  let pat := fun (A : ℤ[X]) (ds : Multiset ℕ) =>
    ∃ p : ℕ, p.Prime ∧ ∃ L : List ((ZMod p)[X]), L.Nodup ∧
      (∀ a ∈ L, a.Monic ∧ Irreducible a) ∧ A.map (Int.castRingHom (ZMod p)) = L.prod ∧
      ds = ((L.map Polynomial.natDegree : Multiset ℕ).filter (fun d => 1 < d))
  ∀ ds, pat Q ds →
    let g := Q.map (Int.castRingHom ℚ)
    letI : Fact ((g.map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits) := ⟨IsAlgClosed.splits _⟩
    ∃ s : g.Gal, (Gal.galActionHom g (AlgebraicClosure ℚ) s).cycleType = ds

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_445673.main := by
  intro localH shapeH liftH n hn
  let A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := (fun i j : Fin (n+1) => (i.val.choose j.val : ℤ) + (j.val.choose i.val : ℤ))
  let P := A.charpoly
  let Q := if P.coeff 0 = 0 then P /ₘ X else P
  let pat := fun (A : ℤ[X]) (ds : Multiset ℕ) =>
    ∃ p : ℕ, p.Prime ∧ ∃ L : List ((ZMod p)[X]), L.Nodup ∧
      (∀ a ∈ L, a.Monic ∧ Irreducible a) ∧ A.map (Int.castRingHom (ZMod p)) = L.prod ∧
      ds = ((L.map Polynomial.natDegree : Multiset ℕ).filter (fun d => 1 < d))
  have mon : P.Monic := Matrix.charpoly_monic _
  have deg : 3 ≤ P.natDegree := by simpa [P] using (show 3 ≤ n+1 by omega)
  have mQ : Q.Monic := by
    dsimp only [Q]
    split_ifs with h
    · obtain ⟨u,e⟩ := X_dvd_iff.mpr h
      rw [e,mul_divByMonic_cancel_left _ monic_X]
      exact monic_X.of_mul_monic_left (e ▸ mon)
    · exact mon
  have E : P.map (Int.castRingHom ℚ) = OMA.S_mo_445673.f n := by
    change A.charpoly.map _ = (OMA.S_mo_445673.U n).charpoly
    rw [← Matrix.charpoly_map]
    congr 1
    ext i j
    change ((Int.castRingHom ℚ) ((i.val.choose j.val : ℤ) + (j.val.choose i.val : ℤ))) = _
    simp [OMA.S_mo_445673.U]
  rw [← E]
  exact reduce_one P Q rfl pat mon deg (localH n hn) (shapeH n hn) (liftH Q mQ)

end
end OMA.R_mo_445673_R1

import OMAStatements.S_oeis_a358746

/-! Scott R. Shannon's odd polygon diameter circles (OEIS A358746).
Two diameter circles sharing a vertex have an explicit second intersection:
the orthogonal projection of that vertex onto the opposite chord. For three
disjoint chords, subtracting their circle equations gives a linear system
whose Cramer numerators test concurrence. Both remaining conditions involve
only divisibility of rational polynomials by the cyclotomic polynomial. -/

namespace DiameterCircles
open Polynomial ComplexConjugate OMA.S_oeis_a358746
theorem prim {n : ℕ} (hn : 0<n) : IsPrimitiveRoot ((Complex.exp (2*Real.pi*Complex.I/n))) n :=
  Complex.isPrimitiveRoot_exp n hn.ne'
theorem root_pow (n k : ℕ) : (Complex.exp (2*Real.pi*Complex.I/n)) ^ k = vert n k := by
  rw [← Complex.exp_nat_mul, vert]
  congr 1
  ring
theorem root_norm (n : ℕ) : ‖(Complex.exp (2*Real.pi*Complex.I/n))‖ = 1 := by
  rw [Complex.norm_exp]
  simp [div_eq_mul_inv, Complex.mul_re, Complex.mul_im]

theorem conjugate_pow {n k : ℕ} (hn : 0<n) (hk : k≤n) :
    (Complex.exp (2*Real.pi*Complex.I/n)) ^ (n-k) = conj (vert n k) := by
  rw [← root_pow, ← Complex.inv_eq_conj (by simp [norm_pow,root_norm])]
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add, Nat.sub_add_cancel hk, (prim hn).pow_eq_one]

theorem dvd_iff_eval {n : ℕ} (hn : 0<n) (f : ℚ[X]) :
    cyclotomic n ℚ ∣ f ↔ aeval ((Complex.exp (2*Real.pi*Complex.I/n))) f = 0 := by
  let _ : NeZero n := ⟨hn.ne'⟩
  rw [(prim hn).minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hn)]
  exact minpoly.dvd_iff

theorem thales {p a b : ℂ} (h : ‖p-(a+b)/2‖ = ‖a-b‖/2) :
    2*p*conj p-(conj a+conj b)*p-(a+b)*conj p+(a*conj b+b*conj a)=0 := by
  rw [show p-(a+b)/2=(2*p-a-b)/2 by ring, norm_div] at h
  norm_num at h
  have hh : ‖2*p-a-b‖ = ‖a-b‖ := by linarith
  have H : Complex.normSq (2*p-a-b) = Complex.normSq (a-b) := by
    rw [← Complex.sq_norm, ← Complex.sq_norm, hh]
  have e := congrArg (fun t : ℝ => (t:ℂ)) H
  change (Complex.normSq (2*p-a-b):ℂ) = (Complex.normSq (a-b):ℂ) at e
  simp only [← Complex.mul_conj, map_sub, map_mul, map_ofNat] at e
  linear_combination e / 2


theorem vert_inj {n i j : ℕ} (hn : 0<n) (hi : i<n) (hj : j<n) (ne : i≠j) :
    vert n i ≠ vert n j := by
  rw [←root_pow, ←root_pow]
  exact fun h => ne ((prim hn).pow_inj hi hj h)

theorem unit_vert (n k : ℕ) : vert n k * conj (vert n k) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ←root_pow, norm_pow, root_norm]
  simp

theorem swap {n : ℕ} {p : ℂ} {i j : ℕ} (h : OnCircle n p (i,j)) :
    OnCircle n p (j,i) := by
  simpa only [OnCircle, add_comm (vert n j), norm_sub_rev (vert n j)] using h

theorem ray {p a b c : ℂ} (hbc : b≠c)
    (ub : b*conj b=1) (uc : c*conj c=1)
    (hb : 2*p*conj p-(conj a+conj b)*p-(a+b)*conj p+(a*conj b+b*conj a)=0)
    (hc : 2*p*conj p-(conj a+conj c)*p-(a+c)*conj p+(a*conj c+c*conj a)=0) :
    b*c*(conj p-conj a)=p-a := by
  have h : (b-c)*(b*c*(conj p-conj a)-(p-a))=0 := by
    linear_combination b*c*(hc-hb) + c*(a-p)*ub - b*(a-p)*uc
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hbc))

theorem projection {p a b c : ℂ} (hp : p≠a) (hbc : b≠c)
    (ub : b*conj b=1) (uc : c*conj c=1)
    (hb : 2*p*conj p-(conj a+conj b)*p-(a+b)*conj p+(a*conj b+b*conj a)=0)
    (hc : 2*p*conj p-(conj a+conj c)*p-(a+c)*conj p+(a*conj c+c*conj a)=0) :
    2*p = a+b+c-b*c*conj a := by
  have L := ray hbc ub uc hb hc
  have line : b*c*conj p+p=b+c := by
    have h : (p-a)*(b*c*conj p+p-(b+c))=0 := by
      linear_combination b*c*hb - (p-b)*L + c*(p-a)*ub
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hp))
  linear_combination line - L

theorem star_impossible {p a b c e : ℂ} (hp : p≠a) (bc : b≠c) (be : b≠e) (ce : c≠e)
    (ub : b*conj b=1) (uc : c*conj c=1) (ue : e*conj e=1)
    (B : ‖p-(a+b)/2‖=‖a-b‖/2) (C : ‖p-(a+c)/2‖=‖a-c‖/2)
    (E : ‖p-(a+e)/2‖=‖a-e‖/2) : False := by
  have L := ray bc ub uc (thales B) (thales C)
  have M := ray be ub ue (thales B) (thales E)
  have eq : b*(c-e)*(conj p-conj a)=0 := by linear_combination L-M
  have nz : b≠0 := by intro h; simp [h] at ub
  exact mul_ne_zero (mul_ne_zero nz (sub_ne_zero.mpr ce))
    (sub_ne_zero.mpr (fun h => hp ((starRingEnd ℂ).injective h))) eq

theorem path_impossible {p a b c e : ℂ} (pa : p≠a) (pb : p≠b) (bc : b≠c) (ae : a≠e)
    (ua : a*conj a=1) (ub : b*conj b=1) (uc : c*conj c=1) (ue : e*conj e=1)
    (odd : b*c+a*e≠0)
    (B : ‖p-(a+b)/2‖=‖a-b‖/2) (C : ‖p-(a+c)/2‖=‖a-c‖/2)
    (E : ‖p-(b+e)/2‖=‖b-e‖/2) : False := by
  have L := ray bc ub uc (thales B) (thales C)
  have B' : ‖p-(b+a)/2‖=‖b-a‖/2 := by simpa only [add_comm b,norm_sub_rev b] using B
  have M := ray ae ua ue (thales B') (thales E)
  have eq : (p-a)*(conj p-conj b)+(p-b)*(conj p-conj a)=0 := by
    linear_combination thales B
  rw [←L,←M] at eq
  have Z : (conj p-conj a)*(conj p-conj b)*(b*c+a*e)=0 := by linear_combination eq
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (fun h => pa ((starRingEnd ℂ).injective h)))
    (sub_ne_zero.mpr (fun h => pb ((starRingEnd ℂ).injective h)))) odd Z

theorem odd_products {n : ℕ} (ho : Odd n) (pos : 0<n) (a b c d : ℕ) :
    vert n a*vert n b+vert n c*vert n d≠0 := by
  have unit (j : ℕ) : (vert n j)^n=1 := by
    rw [←root_pow, pow_right_comm, (prim pos).pow_eq_one, one_pow]
  intro h
  have e : vert n a*vert n b = -(vert n c*vert n d) := by linear_combination h
  have v := congrArg (fun z : ℂ => z^n) e
  change (vert n a*vert n b)^n = (-(vert n c*vert n d))^n at v
  rw [ho.neg_pow,mul_pow,mul_pow,unit,unit,unit,unit] at v
  norm_num at v

theorem eliminate {p q u v s t l m a b c : ℂ}
    (ha : 2*p*q-u*p-v*q+a=0) (hb : 2*p*q-s*p-t*q+b=0)
    (hc : 2*p*q-l*p-m*q+c=0) :
    let D := (s-u)*(m-v)-(l-u)*(t-v)
    let U := (b-a)*(m-v)-(c-a)*(t-v)
    let V := (s-u)*(c-a)-(l-u)*(b-a)
    2*U*V-u*U*D-v*V*D+a*D^2=0 := by
  dsimp only
  have U : (b-a)*(m-v)-(c-a)*(t-v)=((s-u)*(m-v)-(l-u)*(t-v))*p := by
    linear_combination (m-v)*(hb-ha)-(t-v)*(hc-ha)
  have V : (s-u)*(c-a)-(l-u)*(b-a)=((s-u)*(m-v)-(l-u)*(t-v))*q := by
    linear_combination (s-u)*(hc-ha)-(l-u)*(hb-ha)
  rw [U,V]
  linear_combination ((s-u)*(m-v)-(l-u)*(t-v))^2*ha

end DiameterCircles

namespace DiameterPrime
open Polynomial

/-- In prime order, vanishing at a primitive root and at one implies vanishing
at every element with nth power one, including the cyclic group algebra generator. -/
theorem transfer {n : ℕ} (hn : n.Prime) {f : ℚ[X]} (h : cyclotomic n ℚ ∣ f)
    (one : f.eval 1=0) {R : Type*} [CommRing R] [Algebra ℚ R] (z : R) (hz : z^n=1) :
    aeval z f=0 := by
  let _ : Fact n.Prime := ⟨hn⟩
  obtain ⟨g,rfl⟩ := h
  rw [eval_mul,eval_one_cyclotomic_prime] at one
  have nz : (n:ℚ)≠0 := by exact_mod_cast hn.ne_zero
  have hg := (mul_eq_zero.mp one).resolve_left nz
  obtain ⟨k,hk⟩ := dvd_iff_isRoot.mpr (show g.IsRoot 1 from hg)
  have fac : cyclotomic n ℚ*(X-1)=X^n-1 := by
    simpa using cyclotomic_prime_pow_mul_X_pow_sub_one ℚ n 0
  rw [hk, C_1, ←mul_assoc,fac,map_mul,map_sub,map_pow,aeval_X,map_one,hz,sub_self, zero_mul]

/-- At the identity the four positive diagonal contributions dominate the only
two negative terms that can survive distinctness of the endpoints. -/
theorem coefficient_obstruction {G : Type*} [AddCommGroup G]
    (i j k s t : G) (ns : s≠i ∧ s≠j ∧ s≠k) (nt : t≠i ∧ t≠j ∧ t≠k) :
    let e := AddMonoidAlgebra.of' ℚ G
    let U := e i+e j+e k-e (j+k-i)
    let V := e (-i)+e (-j)+e (-k)-e (i-j-k)
    U*V-(e (-s)+e (-t))*U-(e s+e t)*V
      +(e (s-t)+e (t-s))+(e (s-t)+e (t-s))≠0 := by
  classical
  let e := AddMonoidAlgebra.of' ℚ G
  have em (x y : G) : e x*e y=e (x+y) := by simp [e]
  let U := e i+e j+e k-e (j+k-i)
  let V := e (-i)+e (-j)+e (-k)-e (i-j-k)
  change U*V-(e (-s)+e (-t))*U-(e s+e t)*V
      +(e (s-t)+e (t-s))+(e (s-t)+e (t-s))≠0
  intro Z
  have expansion : U*V-(e (-s)+e (-t))*U-(e s+e t)*V+(e (s-t)+e (t-s))+(e (s-t)+e (t-s))=
      e 0+e 0+e 0+e 0+e (j-k)+e (k-j)
      +e (j+k-i-s)+e (j+k-i-t)+e (i-j-k+s)+e (i-j-k+t)+e (s-t)+e (s-t)+e (t-s)+e (t-s)
      -e (i+i-j-k)-e (j+k-i-i)
      -e (i-s)-e (i-t)-e (j-s)-e (j-t)-e (k-s)-e (k-t)
      -e (s-i)-e (t-i)-e (s-j)-e (t-j)-e (s-k)-e (t-k) := by
    simp only [U,V,add_mul,sub_mul,mul_add,mul_sub,em]
    abel_nf
  rw [expansion] at Z
  let coeff := fun a : AddMonoidAlgebra ℚ G => a.coeff 0
  have add (x y) : coeff (x+y)=coeff x+coeff y := by simp [coeff]
  have sub (x y) : coeff (x-y)=coeff x-coeff y := by simp [coeff]
  have cz : coeff 0=0 := by simp [coeff]
  have delta (x:G) : coeff (e x) = if x=0 then 1 else 0 := by
    simp [coeff,e,Finsupp.single_apply]
  have bounds (x:G) : 0≤coeff (e x) ∧ coeff (e x)≤1 := by
    rw [delta]; split <;> norm_num
  have d0 : coeff (e 0)=1 := by simp [delta]
  have zero (x y : G) (ne : x≠y) : coeff (e (x-y))=0 := by simp [delta,sub_ne_zero.mpr ne]
  have C := congrArg coeff Z
  simp only [add,sub,cz,d0, zero s i ns.1, zero i s ns.1.symm, zero t i nt.1, zero i t nt.1.symm, zero s j ns.2.1, zero j s ns.2.1.symm,
    zero t j nt.2.1, zero j t nt.2.1.symm,
    zero s k ns.2.2, zero k s ns.2.2.symm, zero t k nt.2.2, zero k t nt.2.2.symm] at C
  linarith only [C,(bounds (j-k)).1,(bounds (k-j)).1,(bounds (j+k-i-s)).1,(bounds (j+k-i-t)).1,
    (bounds (i-j-k+s)).1,(bounds (i-j-k+t)).1,(bounds (s-t)).1,
    (bounds (t-s)).1,(bounds (i+i-j-k)).2,(bounds (j+k-i-i)).2]

theorem prime_projection {n : ℕ} (hp : n.Prime) (i j k s t : ℕ)
    (hi : i<n) (hj : j<n) (hk : k<n) (hs : s<n) (ht : t<n)
    (ns : s≠i ∧ s≠j ∧ s≠k) (nt : t≠i ∧ t≠j ∧ t≠k) :
    let z := fun h : ℕ => (X : ℚ[X])^h
    let w := fun h : ℕ => (X : ℚ[X])^(n-h)
    let U := z i+z j+z k-z j*z k*w i
    let V := w i+w j+w k-w j*w k*z i
    ¬ cyclotomic n ℚ ∣ U*V-(w s+w t)*U-(z s+z t)*V+2*(z s*w t+z t*w s) := by
  classical
  let e := AddMonoidAlgebra.of' ℚ (ZMod n)
  have ep (r : ℕ) : e 1^r=e (r : ZMod n) := by simp [e,AddMonoidAlgebra.single_pow]
  have unity : e 1^n=1 := by rw [ep,ZMod.natCast_self]; rfl
  dsimp only
  intro dvd
  have H := transfer hp dvd (by norm_num) (e 1) unity
  have neg (r : ℕ) (hr : r<n) : ((n-r : ℕ) : ZMod n) = -(r:ZMod n) := by
    simp [Nat.cast_sub hr.le]
  have em (x y : ZMod n) : e x*e y=e (x+y) := by simp [e]
  simp only [map_add,map_sub,map_mul,map_pow,aeval_X,map_ofNat,ep,
    neg i hi,neg j hj,neg k hk,neg s hs,neg t ht] at H
  change _ = (0 : AddMonoidAlgebra ℚ (ZMod n)) at H
  have inj {a b : ℕ} (ha : a<n) (hb : b<n) (hne : a≠b) :
      (a:ZMod n) ≠ (b:ZMod n) := fun h => hne (((ZMod.natCast_eq_natCast_iff ..).mp h).eq_of_lt_of_lt ha hb)
  apply coefficient_obstruction (i:ZMod n) j k s t
    ⟨inj hs hi ns.1, inj hs hj ns.2.1, inj hs hk ns.2.2⟩
    ⟨inj ht hi nt.1, inj ht hj nt.2.1, inj ht hk nt.2.2⟩
  have swapI : (i:ZMod n)-j-k = -(j:ZMod n) + -(k:ZMod n) + i := by abel
  rw [swapI]
  simpa only [em,two_mul,sub_eq_add_neg,add_assoc] using H

end DiameterPrime

namespace OMA.R_oeis_a358746_R1
open Polynomial ComplexConjugate DiameterCircles OMA.S_oeis_a358746

/-- Project the common endpoint of two chords onto the line through their other ends.
For five distinct endpoints at composite order the projection must avoid the third circle. -/
def H1 : Prop := ∀ n : ℕ, Odd n → 3≤n → ¬ n.Prime → ∀ i j k s t : ℕ,
  i<n → j<n → k<n → s<t → t<n → i≠j → i≠k → j≠k →
  (s≠i ∧ s≠j ∧ s≠k) → (t≠i ∧ t≠j ∧ t≠k) →
  let z := fun h : ℕ => (X : ℚ[X])^h
  let w := fun h : ℕ => (X : ℚ[X])^(n-h)
  let U := z i+z j+z k-z j*z k*w i
  let V := w i+w j+w k-w j*w k*z i
  ¬ cyclotomic n ℚ ∣ U*V-(w s+w t)*U-(z s+z t)*V+2*(z s*w t+z t*w s)

/-- The concurrence residual for six distinct endpoints must be nonzero at a primitive
root. It is computed without solving for an intersection or dividing by a minor. -/
def H2 : Prop := ∀ n : ℕ, Odd n → 3≤n → ∀ a b c : ℕ × ℕ,
  a.1<a.2 → a.2<n → b.1<b.2 → b.2<n → c.1<c.2 → c.2<n →
  (a.1≠b.1 ∧ a.1≠b.2 ∧ a.2≠b.1 ∧ a.2≠b.2) →
  (a.1≠c.1 ∧ a.1≠c.2 ∧ a.2≠c.1 ∧ a.2≠c.2) →
  (b.1≠c.1 ∧ b.1≠c.2 ∧ b.2≠c.1 ∧ b.2≠c.2) →
  let z := fun h : ℕ => (X : ℚ[X])^h
  let w := fun h : ℕ => (X : ℚ[X])^(n-h)
  let u := fun e : ℕ × ℕ => w e.1+w e.2
  let v := fun e : ℕ × ℕ => z e.1+z e.2
  let g := fun e : ℕ × ℕ => z e.1*w e.2+z e.2*w e.1
  let D := (u b-u a)*(v c-v a)-(u c-u a)*(v b-v a)
  let U := (g b-g a)*(v c-v a)-(g c-g a)*(v b-v a)
  let V := (u b-u a)*(g c-g a)-(u c-u a)*(g b-g a)
  ¬ cyclotomic n ℚ ∣ 2*U*V-u a*U*D-v a*V*D+g a*D^2

theorem shared (arith : H1) {n i j k s t : ℕ} (ho : Odd n) (hn : 3≤n)
    (hi : i<n) (hj : j<n) (hk : k<n) (hst : s<t) (ht : t<n)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (hij' : ¬ ((s=i ∧ t=j) ∨ (s=j ∧ t=i))) (hik' : ¬ ((s=i ∧ t=k) ∨ (s=k ∧ t=i)))
    {p : ℂ} (outside : ∀ l<n, p≠vert n l) (ab : OnCircle n p (i,j)) (ac : OnCircle n p (i,k))
    (other : OnCircle n p (s,t)) : False := by
  have pos : 0<n := by omega
  have hp := outside i hi
  have avoid (l r : ℕ) (hr : r<n) (L : OnCircle n p (l,r))
      (N : ¬ ((l=i ∧ r=j) ∨ (l=j ∧ r=i)))
      (M : ¬ ((l=i ∧ r=k) ∨ (l=k ∧ r=i))) : l≠i ∧ l≠j ∧ l≠k := by
    refine ⟨?_,?_,?_⟩
    · intro e
      subst l
      apply star_impossible hp (vert_inj pos hj hk hjk)
        (vert_inj pos hj hr (by grind)) (vert_inj pos hk hr (by grind))
        (unit_vert n j) (unit_vert n k) (unit_vert n r) ab ac L
    · intro e
      subst l
      apply path_impossible hp (outside j hj) (vert_inj pos hj hk hjk)
        (vert_inj pos hi hr (by grind)) (unit_vert n i) (unit_vert n j) (unit_vert n k)
        (unit_vert n r) (odd_products ho pos j k i r) ab ac L
    · intro e
      subst l
      apply path_impossible hp (outside k hk) (vert_inj pos hk hj hjk.symm)
        (vert_inj pos hi hr (by grind)) (unit_vert n i) (unit_vert n k) (unit_vert n j)
        (unit_vert n r) (odd_products ho pos k j i r) ac ab L
  have ns := avoid s t ht other hij' hik'
  have nt := avoid t s (hst.trans ht) (swap other) (by grind) (by grind)
  have P := projection hp (vert_inj pos hj hk hjk) (unit_vert n j) (unit_vert n k)
    (thales ab) (thales ac)
  have Q := congrArg (fun x : ℂ => conj x) P
  simp only [map_mul,map_ofNat,map_sub,map_add,starRingEnd_self_apply] at Q
  have reduced := fun h => arith n ho hn h i j k s t hi hj hk hst ht hij hik hjk ns nt
  apply (Classical.em n.Prime).elim
    (fun prime => DiameterPrime.prime_projection prime i j k s t hi hj hk (hst.trans ht) ht ns nt)
    reduced
  apply (dvd_iff_eval pos _).2
  simp only [map_add,map_sub,map_mul,map_pow,aeval_X,map_ofNat]
  simp only [conjugate_pow pos hi.le,conjugate_pow pos hj.le,conjugate_pow pos hk.le,
    conjugate_pow pos ht.le,conjugate_pow pos (hst.trans ht).le]
  simp only [root_pow]
  rw [←P,←Q]
  linear_combination 2 * thales other

theorem separate (arith : H1) {n : ℕ} (ho : Odd n) (hn : 3≤n) {p : ℂ}
    (outside : ∀ k<n, p≠vert n k) (a b c : ℕ × ℕ)
    (ha : a.1<a.2 ∧ a.2<n ∧ OnCircle n p a) (hb : b.1<b.2 ∧ b.2<n ∧ OnCircle n p b)
    (hc : c.1<c.2 ∧ c.2<n ∧ OnCircle n p c) (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    a.1≠b.1 ∧ a.1≠b.2 ∧ a.2≠b.1 ∧ a.2≠b.2 := by
  obtain ⟨u,v⟩ := a
  obtain ⟨w,x⟩ := b
  obtain ⟨s,t⟩ := c
  change u<v ∧ v<n ∧ _ at ha
  change w<x ∧ x<n ∧ _ at hb
  change s<t ∧ t<n ∧ _ at hc
  have A := ha.2.2
  have B := hb.2.2
  have R := hc.2.2
  have As := swap A
  have Bs := swap B
  have uv := ha.1
  have wx := hb.1
  have st := hc.1
  have vn := ha.2.1
  have xn := hb.2.1
  have tn := hc.2.1
  have un := uv.trans vn
  have wn := wx.trans xn
  constructor
  · intro h
    change u=w at h
    subst w
    apply shared arith ho hn un vn xn st tn uv.ne wx.ne _ _ _ outside A B R <;> grind
  constructor
  · intro h
    change u=x at h
    subst x
    apply shared arith ho hn un vn wn st tn uv.ne wx.ne' _ _ _ outside A Bs R <;> grind
  constructor
  · intro h
    change v=w at h
    subst w
    apply shared arith ho hn vn un xn st tn uv.ne' wx.ne _ _ _ outside As B R <;> grind
  · intro h
    change v=x at h
    subst x
    apply shared arith ho hn vn un wn st tn uv.ne' wx.ne' _ _ _ outside As Bs R <;> grind

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a358746.main := by
  intro incident disjoint n ho hn p outside lower
  let S := {s : ℕ × ℕ | s.1<s.2 ∧ s.2<n ∧ OnCircle n p s}
  change 2 ≤ S.ncard at lower
  change S.ncard = 2
  by_contra! many
  have ht : 2<S.ncard := by omega
  have fin : S.Finite := ((Set.finite_Iio n).prod (Set.finite_Iio n)).subset
    (fun s hs => ⟨hs.1.trans hs.2.1, hs.2.1⟩)
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := (Set.two_lt_ncard_iff fin).1 ht
  have pos : 0<n := by omega
  apply disjoint n ho hn a b c ha.1 ha.2.1 hb.1 hb.2.1 hc.1 hc.2.1
    (separate incident ho hn outside a b c ha hb hc hab hac hbc)
    (separate incident ho hn outside a c b ha hc hb hac hab hbc.symm)
    (separate incident ho hn outside b c a hb hc ha hbc hab.symm hac.symm)
  apply (dvd_iff_eval pos _).2
  simp only [map_add,map_sub,map_mul,map_pow,aeval_X,map_ofNat]
  simp only [conjugate_pow pos (ha.1.trans ha.2.1).le,conjugate_pow pos ha.2.1.le,
    conjugate_pow pos (hb.1.trans hb.2.1).le,conjugate_pow pos hb.2.1.le,
    conjugate_pow pos (hc.1.trans hc.2.1).le,conjugate_pow pos hc.2.1.le]
  simp only [root_pow]
  exact eliminate (thales ha.2.2) (thales hb.2.2) (thales hc.2.2)

end OMA.R_oeis_a358746_R1

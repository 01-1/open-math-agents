import OMAStatements.S_oeis_a266734
-- Credit: @minimumnz
/-!
A266734. The four-step operator is a sum of two polynomial divergences for
the SU(3) Weyl constant term. The original counting identification follows
from RSK and orthogonality of alternants. The constant-term integration
identities and the complete arithmetic certificate are in the accompanying
written proof and standalone program.
-/
namespace OMA.R_oeis_a266734_R1
open MvPolynomial OMA.S_oeis_a266734

def H1 : Prop :=
  let e (i : ℤ × ℤ) : AddMonoidAlgebra ℚ (ℤ × ℤ) := AddMonoidAlgebra.single i 1
  let x := e (1,0)
  let y := e (0,1)
  let z := e (-1,-1)
  let weight := (-(1/6):ℚ) • ((x-y)^2*(x-z)^2*(y-z)^2)
  let sub := MvPolynomial.aeval (R:=ℚ) (fun i : Fin 2 => if i=0 then x+y+z else x*y+x*z+y*z)
  let L : MvPolynomial (Fin 2) ℚ →ₗ[ℚ] ℚ :=
    (Finsupp.lapply (0,0)).comp ((AddMonoidAlgebra.coeffLinearEquiv ℚ (S:=ℚ) (M:=ℤ × ℤ)).toLinearMap.comp
      ((LinearMap.mulLeft ℚ weight).comp sub.toLinearMap))
  ∀ n : ℕ, L (((X (0:Fin 2) : MvPolynomial (Fin 2) ℚ)^2*((X (1:Fin 2) : MvPolynomial (Fin 2) ℚ)^2-(X (0:Fin 2) : MvPolynomial (Fin 2) ℚ)))^n)=(a n:ℚ)

def H2 : Prop :=
  let e (i : ℤ × ℤ) : AddMonoidAlgebra ℚ (ℤ × ℤ) := AddMonoidAlgebra.single i 1
  let x := e (1,0)
  let y := e (0,1)
  let z := e (-1,-1)
  let weight := (-(1/6):ℚ) • ((x-y)^2*(x-z)^2*(y-z)^2)
  let sub := MvPolynomial.aeval (R:=ℚ) (fun i : Fin 2 => if i=0 then x+y+z else x*y+x*z+y*z)
  let L : MvPolynomial (Fin 2) ℚ →ₗ[ℚ] ℚ :=
    (Finsupp.lapply (0,0)).comp ((AddMonoidAlgebra.coeffLinearEquiv ℚ (S:=ℚ) (M:=ℤ × ℤ)).toLinearMap.comp
      ((LinearMap.mulLeft ℚ weight).comp sub.toLinearMap))
  let U := (X (0:Fin 2) : MvPolynomial (Fin 2) ℚ)
  let V := (X (1:Fin 2) : MvPolynomial (Fin 2) ℚ)
  let g₁ (f : MvPolynomial (Fin 2) ℚ) := (2*U^2-6*V)*pderiv 0 f+(U*V-9)*pderiv 1 f
  let g₂ (f : MvPolynomial (Fin 2) ℚ) := (U*V-9)*pderiv 0 f+(2*V^2-6*U)*pderiv 1 f
  ∀ f : MvPolynomial (Fin 2) ℚ, L (g₁ f+8*U*f)=0 ∧ L (g₂ f+8*V*f)=0

/-- The polynomial differential certificate, independent of any moment functional.
Explicit coefficients and their ring-checked identity accompany the submission. -/
def H3 : Prop :=
  let R := MvPolynomial (Fin 2) ℚ
  let U : R := X 0
  let V : R := X 1
  let P := U^2*(V^2-U)
  let g₁ (f:R) : R := (2*U^2-6*V)*pderiv 0 f+(U*V-9)*pderiv 1 f
  let g₂ (f:R) : R := (U*V-9)*pderiv 0 f+(2*V^2-6*U)*pderiv 1 f
  let B₁ (f:R) : R := g₁ f+8*U*f
  let B₂ (f:R) : R := g₂ f+8*V*f
  let c0 (x:ℚ) : ℚ := 3*x*(x + 1)^2*(2*x + 1)^2*(146949290712243118000*x^2 - 608794959941727250938*x + 620202643096396011773)
  let c1 (x:ℚ) : ℚ := -x*(94389117512395618060544*x^6 - 419724075420172456531120*x^5 + 442263508538458916585360*x^4 + 229131363207555256548194*x^3 - 477880029525553894746823*x^2 + 160086316440678171209939*x - 11163647575735128211914)
  let c2 (x:ℚ) : ℚ := -(3*x - 3)*(23820522077322908587584*x^6 - 1446304460086201780480376*x^5 + 11080409117453774846145540*x^4 - 35494287160655892321199502*x^3 + 57163416479212379649118767*x^2 - 45988763994280198223305139*x + 14778623468656583258390502)
  let c3 (x:ℚ) : ℚ := (36*x - 72)*(41902292735037258217056*x^6 - 783254865433733876219472*x^5 + 5235970136340811777332552*x^4 - 17094365117036393449118734*x^3 + 29518557363755878023892305*x^2 - 25895204716899392803468055*x + 9075752633781608162944050)
  let c4 (x:ℚ) : ℚ := -(x - 3)^2*(2*x - 7)^2*(8748*x - 17496)*(125877543736438014048*x^2 - 450267700517870762570*x + 370949541619209268475)
  let Q (x:ℚ) : R := C (c0 x)*P^4 + C (c1 x)*P^3 + C (c2 x)*P^2 + C (c3 x)*P^1 + C (c4 x)*P^0
  ∀ x : ℚ, ∃ a b : R,
    6*P*Q x=P*(B₁ a+B₂ b)+C (x-4)*(a*g₁ P+b*g₂ P)

theorem combine_weighted {R : Type*} [CommRing R] [IsDomain R]
    (p pm q t a b g₁ g₂ ba bb w₁ w₂ : R) (hp : p ≠ 0)
    (cert : 6*p*q=p*(ba+bb)+t*(a*g₁+b*g₂))
    (e1 : p*w₁=pm*(p*ba+t*a*g₁)) (e2 : p*w₂=pm*(p*bb+t*b*g₂)) :
    6*(pm*q)=w₁+w₂ := by
  apply mul_left_cancel₀ hp
  linear_combination pm*cert-e1-e2

set_option maxHeartbeats 160000000 in
set_option maxRecDepth 10000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a266734.main := by
  classical
  let U : (MvPolynomial (Fin 2) ℚ) := X 0
  let V : (MvPolynomial (Fin 2) ℚ) := X 1
  let P : (MvPolynomial (Fin 2) ℚ) := U^2*(V^2-U)
  let functional : (MvPolynomial (Fin 2) ℚ) →ₗ[ℚ] ℚ :=
    let e (i : ℤ × ℤ) : AddMonoidAlgebra ℚ (ℤ × ℤ) := AddMonoidAlgebra.single i 1
    let x := e (1,0)
    let y := e (0,1)
    let z := e (-1,-1)
    let weight := (-(1/6):ℚ) • ((x-y)^2*(x-z)^2*(y-z)^2)
    let sub := MvPolynomial.aeval (R:=ℚ) (fun i : Fin 2 => if i=0 then x+y+z else x*y+x*z+y*z)
    let L : MvPolynomial (Fin 2) ℚ →ₗ[ℚ] ℚ :=
      (Finsupp.lapply (0,0)).comp ((AddMonoidAlgebra.coeffLinearEquiv ℚ (S:=ℚ) (M:=ℤ × ℤ)).toLinearMap.comp
        ((LinearMap.mulLeft ℚ weight).comp sub.toLinearMap))
    L

  let g₁ (f:(MvPolynomial (Fin 2) ℚ)) : (MvPolynomial (Fin 2) ℚ) := (2*U^2-6*V)*pderiv 0 f+(U*V-9)*pderiv 1 f
  let g₂ (f:(MvPolynomial (Fin 2) ℚ)) : (MvPolynomial (Fin 2) ℚ) := (U*V-9)*pderiv 0 f+(2*V^2-6*U)*pderiv 1 f
  let B₁ (f:(MvPolynomial (Fin 2) ℚ)) : (MvPolynomial (Fin 2) ℚ) := g₁ f+8*U*f
  let B₂ (f:(MvPolynomial (Fin 2) ℚ)) : (MvPolynomial (Fin 2) ℚ) := g₂ f+8*V*f
  let c0 (x:ℚ) : ℚ := 3*x*(x + 1)^2*(2*x + 1)^2*(146949290712243118000*x^2 - 608794959941727250938*x + 620202643096396011773)
  let c1 (x:ℚ) : ℚ := -x*(94389117512395618060544*x^6 - 419724075420172456531120*x^5 + 442263508538458916585360*x^4 + 229131363207555256548194*x^3 - 477880029525553894746823*x^2 + 160086316440678171209939*x - 11163647575735128211914)
  let c2 (x:ℚ) : ℚ := -(3*x - 3)*(23820522077322908587584*x^6 - 1446304460086201780480376*x^5 + 11080409117453774846145540*x^4 - 35494287160655892321199502*x^3 + 57163416479212379649118767*x^2 - 45988763994280198223305139*x + 14778623468656583258390502)
  let c3 (x:ℚ) : ℚ := (36*x - 72)*(41902292735037258217056*x^6 - 783254865433733876219472*x^5 + 5235970136340811777332552*x^4 - 17094365117036393449118734*x^3 + 29518557363755878023892305*x^2 - 25895204716899392803468055*x + 9075752633781608162944050)
  let c4 (x:ℚ) : ℚ := -(x - 3)^2*(2*x - 7)^2*(8748*x - 17496)*(125877543736438014048*x^2 - 450267700517870762570*x + 370949541619209268475)
  let Q (x:ℚ) : (MvPolynomial (Fin 2) ℚ) := C (c0 x)*P^4 + C (c1 x)*P^3 + C (c2 x)*P^2 + C (c3 x)*P^1 + C (c4 x)*P^0
  have P_ne : P ≠ 0 := by
    intro h
    have hh := congrArg (eval (fun i : Fin 2 => if i=0 then (1:ℚ) else 0)) h
    norm_num [P,U,V] at hh

  have product_rule (i:Fin 2) (p f:(MvPolynomial (Fin 2) ℚ)) (m:ℕ) :
      p*pderiv i (f*p^m) = p^m*(p*pderiv i f+(m:(MvPolynomial (Fin 2) ℚ))*f*pderiv i p) := by
    rw [pderiv_mul,pderiv_pow]
    cases m with
    | zero => simp
    | succ m => simp only [Nat.succ_sub_one,pow_succ]; ring

  have weighted₁ (f:(MvPolynomial (Fin 2) ℚ)) (m:ℕ) :
      P*B₁ (f*P^m) = P^m*(P*B₁ f+(m:(MvPolynomial (Fin 2) ℚ))*f*g₁ P) := by
    unfold B₁ g₁
    linear_combination (2*U^2-6*V)*product_rule 0 P f m + (U*V-9)*product_rule 1 P f m
  have weighted₂ (f:(MvPolynomial (Fin 2) ℚ)) (m:ℕ) :
      P*B₂ (f*P^m) = P^m*(P*B₂ f+(m:(MvPolynomial (Fin 2) ℚ))*f*g₂ P) := by
    unfold B₂ g₂
    linear_combination (U*V-9)*product_rule 0 P f m + (2*V^2-6*U)*product_rule 1 P f m

  intro h1 h2 h3 n hn x hx
  change ∀ k:ℕ, functional (P^k)=(a k:ℚ) at h1
  change ∀ f:(MvPolynomial (Fin 2) ℚ), functional (B₁ f)=0 ∧ functional (B₂ f)=0 at h2
  let m := n-4
  have hnm : n=m+4 := by dsimp [m]; omega
  have hx4 : C (x-4) = (m:(MvPolynomial (Fin 2) ℚ)) := by
    rw [hx,hnm]; push_cast; simp only [map_add,map_sub,map_ofNat,map_natCast]; ring
  obtain ⟨aa,bb,cert⟩ := h3 x
  change 6*P*Q x=P*(B₁ aa+B₂ bb)+C (x-4)*(aa*g₁ P+bb*g₂ P) at cert
  rw [hx4] at cert
  have ident := combine_weighted P (P^m) (Q x) (m:(MvPolynomial (Fin 2) ℚ))
    aa bb (g₁ P) (g₂ P) (B₁ aa) (B₂ bb) (B₁ (aa*P^m)) (B₂ (bb*P^m))
    P_ne cert (weighted₁ aa m) (weighted₂ bb m)
  have hz : functional (6*(P^m*Q x))=0 := by
    rw [ident,map_add,(h2 _).1,(h2 _).2,add_zero]
  have mulC (c:ℚ) (f:(MvPolynomial (Fin 2) ℚ)) : functional (C c*f)=c*functional f := by
    rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
  have hq : functional (P^m*Q x)=0 := by
    change functional (C (6:ℚ)*(P^m*Q x))=0 at hz
    rw [mulC] at hz; linarith
  have expand : P^m*Q x = C (c0 x)*P^(m+4) + C (c1 x)*P^(m+3) + C (c2 x)*P^(m+2) + C (c3 x)*P^(m+1) + C (c4 x)*P^(m+0) := by
    simp only [Q,pow_add]; ring
  rw [expand] at hq
  simp only [map_add,mulC,h1] at hq
  rw [show m+4=n by omega] at hq
  rw [show m+3=n-1 by omega] at hq
  rw [show m+2=n-2 by omega] at hq
  rw [show m+1=n-3 by omega] at hq
  rw [show m+0=n-4 by omega] at hq
  unfold c0 c1 c2 c3 c4 at hq
  linear_combination hq
end OMA.R_oeis_a266734_R1

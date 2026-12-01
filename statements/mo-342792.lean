import Mathlib
/-! # Pushforward of covering maps
https://mathoverflow.net/questions/342792

Work in the monodromy description stipulated in the question. A fiber generator
is a sheet together with a path from its image to the destination. -/
namespace OMA.S_mo_342792
open CategoryTheory
universe u
variable {A B : Type u} [Groupoid.{u} A] [Groupoid.{u} B] (F : A ⥤ B) (X : A ⥤ Type u)
abbrev Gen (b : B) := Σ a, X.obj a × (F.obj a ⟶ b)
inductive Slide (b : B) : Gen F X b → Gen F X b → Prop where
 | path {a a' : A} (p : a ⟶ a') (x : X.obj a) (q : F.obj a' ⟶ b) : Slide b ⟨a,x,F.map p ≫ q⟩ ⟨a',X.map p x,q⟩
abbrev Fiber (b : B) := Quot (Slide F X b)
def sheet {b : B} (a : A) (x : X.obj a) (p : F.obj a ⟶ b) : Fiber F X b := Quot.mk _ ⟨a,x,p⟩
def Cyc (d : ℤ) := Quot (fun i j : ℤ => j = i+d)
def idx (d i : ℤ) : Cyc d := Quot.mk _ i
def shift (d t : ℤ) : Cyc d → Cyc d := Quot.map (· + t) (by intros; omega)
theorem main :
 (∀ (A B : Type u) [Groupoid.{u} A] [Groupoid.{u} B] (F : A ⥤ B) (X : A ⥤ Type u),
 ∃ (P : B ⥤ Type u) (e : ∀ b, P.obj b ≃ Fiber F X b),
 (∀ {b c} (t : b ⟶ c) a x (p : F.obj a ⟶ b), e c (P.map t ((e b).symm (sheet F X a x p))) = sheet F X a x (p ≫ t)) ∧
 ∀ (Y : B ⥤ Type u) (h : X ⟶ F ⋙ Y), ∃! l : P ⟶ Y, ∀ a x, l.app (F.obj a) ((e _).symm (sheet F X a x (𝟙 _))) = h.app a x) ∧
 (∀ (n k : ℤ), 0 < n → 0 < k → ∃ i : Cyc n → Cyc (k*n), (∀ j, i (idx n j) = idx (k*n) (k*j)) ∧
 ∀ (Y : Type u) (s : ℤ → Y → Y), (∀ y, s 0 y = y) → (∀ a b y, s (a+b) y = s a (s b y)) →
 ∀ h : Cyc n → Y, (∀ t x, h (shift n t x) = s (k*t) (h x)) → ∃! l : Cyc (k*n) → Y, (∀ t x, l (shift _ t x) = s t (l x)) ∧ l ∘ i = h) ∧
 (∀ (Y : Type u) (s : ℤ → Y → Y), (∀ y, s 0 y = y) → (∀ a b y, s (a+b) y = s a (s b y)) → ∀ y, ∃! l : ℤ → Y, l 0 = y ∧ ∀ t j, l (j+t) = s t (l j)) := by sorry
end OMA.S_mo_342792

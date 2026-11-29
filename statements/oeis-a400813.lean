import Mathlib

/-!
# Major star triples in a Spectre supertile (OEIS A400813)

Source: https://oeis.org/A400813 and its edit history.
Geometry: Smith, Myers, Kaplan and Goodman-Strauss, Fig. 2.2 (arXiv:2305.17743),
and Kaplan's patch generator, https://cs.uwaterloo.ca/~csk/spectre/spectre.js.
Credit: @darylmartis
-/

namespace OMA.S_oeis_a400813

/-- Coefficients of 1, ζ, ζ², ζ³ in the plane, with ζ = exp(πi/6). -/
abbrev Point := ℤ × ℤ × ℤ × ℤ

/-- Multiplication by ζ uses ζ⁴ = ζ² − 1. -/
def turn (p : Point) : Point :=
  let (a, b, c, d) := p
  (-d, a, b + d, c)

def rotate (k : ℕ) (p : Point) : Point := turn^[k] p

/-- Reflection in the vertical axis, z ↦ −conj(z). -/
def reflect (p : Point) : Point :=
  let (a, b, c, d) := p
  (-a - c, -b, c, b + d)

/-- Vertex i starts edge i in Kaplan's zero-based numbering. Each entry
gives the direction of a unit edge in multiples of π/6. -/
def vertex (i : ℕ) : Point :=
  let directions : List ℕ := [0, 10, 1, 3, 0, 2, 5, 7, 4, 6, 6, 8, 11, 9]
  ((directions.take i).map (fun k => rotate k (1, 0, 0, 0))).sum

abbrev Quad := Fin 4 → Point

/-- A placement before the common reflection at the end of an inflation. -/
structure Placement where
  angle : ℕ
  shift : Point

def Placement.apply (t : Placement) (p : Point) : Point := t.shift + rotate t.angle p

/-- The new child attaches its anchor j to anchor i of the previous child. -/
def attach (q : Quad) (previous : Placement) (angle : ℕ) (i j : Fin 4) : Placement :=
  ⟨angle, previous.apply (q i) - rotate angle (q j)⟩

/-- Absolute child angles in units of π/6. The anchors are shared by both
supertile types, including when the third child is omitted. -/
def placements (q : Quad) : Fin 8 → Placement :=
  let t0 : Placement := ⟨0, 0⟩
  let t1 := attach q t0 2 3 1
  let t2 := attach q t1 2 2 0
  let t3 := attach q t2 4 3 1
  let t4 := attach q t3 6 3 1
  let t5 := attach q t4 6 2 0
  let t6 := attach q t5 8 3 1
  let t7 := attach q t6 4 3 3
  ![t0, t1, t2, t3, t4, t5, t6, t7]

/-- Each list has one marked corner (vertex 5) per constituent tile.
The eight non-Gamma labels have the same uncoloured geometry. Gamma is
the Mystic, whose level-zero patch consists of two Spectres. -/
structure Patches where
  quad : Quad
  ordinary : List Point
  mystic : List Point

def base : Patches :=
  ⟨![vertex 3, vertex 5, vertex 7, vertex 11], [vertex 5],
    [vertex 5, vertex 8 + rotate 1 (vertex 5)]⟩

def inflate (p : Patches) : Patches :=
  let ts := placements p.quad
  let place (i : Fin 8) (z : Point) := reflect ((ts i).apply z)
  let child (i : Fin 8) := (if i = 7 then p.mystic else p.ordinary).map (place i)
  let slots := List.finRange 8
  ⟨![place 6 (p.quad 2), place 5 (p.quad 1), place 3 (p.quad 2), place 0 (p.quad 1)],
    slots.flatMap child, (slots.filter (fun i => i != 2)).flatMap child⟩

/-- All tiles in a patch have the same handedness. Three copies of the
120-degree corner at a point fill the full turn, so they are related by
120-degree rotations. At vertex 5 the squared circumradius of the triple
is 10 + 5√3, versus 10 + 3√3 at vertex 7. Counting distinct marked points
of multiplicity three therefore counts each major triple once. -/
def a (n : ℕ) : ℕ :=
  let marks := (inflate^[n] base).ordinary
  (marks.toFinset.filter (fun p => marks.count p = 3)).card

/-- Both conjectures in the OEIS entry. The denominator of the ordinary
generating function has constant term one, so we can clear it in ℤ⟦X⟧. -/
theorem main :
    (∀ n : ℕ, 5 ≤ n →
      (a n : ℤ) = 13 * (a (n - 1) : ℤ) - 44 * (a (n - 2) : ℤ)
        + 28 * (a (n - 3) : ℤ) + 5 * (a (n - 4) : ℤ) - (a (n - 5) : ℤ)) ∧
    (let x := (PowerSeries.X : PowerSeries ℤ)
     PowerSeries.mk (fun n => (a n : ℤ)) *
       ((1 - x) * (1 - 8 * x + x ^ 2) * (1 - 4 * x - x ^ 2)) =
       2 * x ^ 3 * (9 + x)) := by
  sorry

end OMA.S_oeis_a400813

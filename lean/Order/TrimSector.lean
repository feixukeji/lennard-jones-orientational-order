import Order.OldBoundary

noncomputable section
open LJ LJ.Local Real Finset Filter MeasureTheory
open scoped Classical
namespace Orient.Rec
open Concrete Code

lemma trim_sector {r : Run} {j : ℕ} {p : Period} {Y : Cloud} (hy : r.admissible j p Y)
    (k : ℕ) : separated p r.a.η (keepBits k Y) ∧
      ∀ x ∈ keepBits k Y, x.1 ∈ p.domain := by
  constructor
  · intro x hx y hy' ne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy'
    exact hy.2.2.2.2 a ha b hb (by rintro rfl; contradiction)
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  exact (hy.2.2.2.1 _ ha).1

def cutSource (a : Params) (i : ℕ) (p : Period) (b : Record) (x : b.Space) (P : Patch) : Patch :=
  fun v => if v ∈ extend (patch (a.R i) true) then moved p b x (P v) else 0

def trial (a : Params) (i : ℕ) (p : Period) (W : Patch) (z : Plane) : Channel :=
  (z,∅,outsideLabels a i p W)

lemma cut_agree {a : Params} {i : ℕ} {p : Period} {b : Record} {x : b.Space} {P : Patch}
    (v) (m : v ∈ extend (patch (a.R i) true)) :
    cutSource a i p b x P v = moved p b x (P v) := ite_eq_left m

lemma cut_stars {r : Run} {B : Book} {j i : ℕ} {p : Period} {b : Record}
    {X Y : Cloud} {P : Patch} {c : Plane} {γ : ℝ} {x : b.Space} {N : ℕ → Finset Plane}
    (R : Fibre.Ready r j) (hr : LargeR r.a)
    (hx : r.admissible j p X) (hy : r.admissible j p Y)
    (net : Hierarchy p (step r j) (active r j p X) N)
    (hc : c ∈ clean r j p X N i) (hij : i < j)
    (enc : Encoding r j B) (eq : B.encode = encode r) (lo : 0 < γ) (hi : γ < 1)
    (src : B.encode γ j p X = b) (dst : B.encode γ j p Y = {b with lift := x})
    (h : ringPatch r j p X i c P) :
    let W := cutSource r.a i p b x P
    ∀ v ∈ patch (r.a.R i) true, Concrete.star (support p (keepBits (r.a.topBit i) Y))
      (r.spacing i) (r.a.τ/2) r.a.τ 1.3 (W v) (fun k => W (v+eu k)) = 1 := by
  intro W v hv
  have spoke (k) : W (v+eu k) = moved p b x (P (v+eu k)) :=
    cut_agree _ (mem_union_right _ (mem_image.mpr ⟨(v,k),mem_product.mpr ⟨hv,mem_univ _⟩,rfl⟩))
  have top : W v = moved p b x (P v) := cut_agree _ (Swap.in_extended hv)
  simp only [top,spoke]
  exact ring_stars R hr hx hy net hc hij enc eq lo hi src dst h v hv

lemma old_spacing {r : Run} {j i : ℕ}
    (R : Fibre.Ready r j) (hij : i < j) (hl : 0 < r.spacing j) :
    0 < r.spacing i ∧ r.spacing i ≤ 1 ∧ r.spacing j ≤ 1 ∧ r.spacing i ≤ 1.01*r.spacing j := by
  have le (k) (hk : k ≤ j) : r.spacing k ≤ 1 :=
    (Exp.ell_le (hn _) r.a.w.hm (R.valid.2.2.2.1.le.trans (R.spaced.1 k hk).1.1)).trans
      (Vib.spacing_le_one (hn _) r.a.w.hm)
  have ht := R.valid.2.2.2.2.2.2.1
  have inc := (Evo.Low.tolerance r.a ht i).2.1
  have top := (Evo.Low.tolerance r.a ht (i+1)).2.2
  have m := (Fibre.tol_bounds ht i).1
  have d := mul_le_mul_of_nonneg_right R.int.2.2.2.1 (sub_nonneg.mpr inc.le)
  have drift := abs_le.mp ((R.spaced.2 i hij).1.trans d)
  exact ⟨(div_pos_iff_of_pos_right hl).mp (by linarith [R.int.2.2.1]),
    le i hij.le,le j le_rfl,(div_le_iff₀ hl).mp (by linarith [R.int.2.2.1])⟩

end Orient.Rec

import Order.CollarWalls
import Order.GraphCut
import Order.PlaceSpokes
import Order.SpokeValues
import Order.GraphTestField

/-! A complete test list, including repetitions, agrees with the
intrinsic list after changing the first spoke. Only the sum of a
function of test lengths is asserted to be invariant. -/
noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

variable {b : Record} {p : Period} {y : b.Space} {l q r R : ℝ}
    (G : Net b p y l q) {s : G.Sites} {M K top : ℕ} {D : Finset Lattice}

lemma operator_norm {a : Params} (hb : 0 < a.b) (i : TestIndex b top) (z : InputVec b) :
    ‖G.operator a i z‖ =
      √(2^i.2.1.val)*frob ((tests (2^i.2.1.val)).get i.2.2
        (G.diff false ((flatten b).symm z) (G.root i.1))) / (a.b*√a.β) := by
  rw [operator,ContinuousLinearMap.comp_apply,contrast,smul_apply,norm_smul,
    Real.norm_of_nonneg (by positivity)]
  change _ * ‖fourCoords _‖ = _
  rw [fourCoords_norm,div_mul_eq_mul_div]
  rfl

lemma grouped_tests {a : Params} (hb : 0 < a.b) (chart : G.chartAt s M)
    (size : narrow D M) (hr : 2*R ≤ M) (p₀ : Block.Frame D K)
    (u : InputVec b) (Y : Field K)
    (align : ∀ v ∈ D, G.readPatch s ((flatten b).symm u) v = Y (p₀.atSite v))
    {x : Lattice} (hx : x ∈ Block.interior D R) {i : Fin b.free}
    (mapped : G.ext.map i = (move G.frame x s).1)
    (k : Fin (top+1)) (small : 4*(2:ℝ)^k.val ≤ R) (F : ℝ → ℝ) :
    ∑ d : Mod.Test k.val, F ‖G.operator a (m := top) (i,⟨k,d⟩) u‖ =
      ∑ d : Mod.Test k.val, F ‖Mod.wallMap a (p₀.atSite x) k.val d Y‖ := by
  obtain ⟨h,e⟩ := G.oriented_fiber (s := s) (x := x) (i := G.root i) mapped
  let X := G.diff false ((flatten b).symm u) (G.root i)
  let V := periodic Y (p₀.atSite x)
  have same (v : Lattice) (hv : v ∈ ball (4*2^k.val)) :
      (symmetry h false).Q (X v) = V (turn h false v) + -Y (p₀.atSite x) := by
    have len : (hex v:ℝ) ≤ 4*2^k.val := by exact_mod_cast Rec.Fibre.in_ball.mp hv
    unfold X
    rw [e]
    exact G.chart_relative chart size hr p₀ _ Y align hx h v (len.trans small)
  have perm := contrast_perm _ (by positivity : 0 < 2^k.val) X V h _ same
  let cost (t : ℝ) := F (√(2^k.val)*t/(a.b*√a.β))
  have sums := (perm.map cost).sum_eq
  simp only [List.map_map,Function.comp_def,Mod.list_index] at sums
  simp only [G.operator_norm hb,Mod.wallMap_norm hb]
  exact sums

lemma zero_test {a : Params} {ζ : Lattice → ℝ} (chart : G.chartAt s M)
    (size : narrow D M) (hr : 2*R ≤ M) (safe : Block.Protected D R ζ)
    {w : InputVec b} (supp : G.supported s D ζ ((flatten b).symm w))
    (i : TestIndex b top) (outside : G.root i.1 ∉ G.innerSpokes s D R)
    (small : 4*(2:ℝ)^i.2.1.val ≤ R) :
    G.operator a i w = 0 := by
  let X := G.diff false ((flatten b).symm w) (G.root i.1)
  have vanish (v : Lattice) (hv : v ∈ ball (4*2^i.2.1.val)) : X v = 0 := by
    have len : (hex v:ℝ) ≤ 4*2^i.2.1.val := by exact_mod_cast Rec.Fibre.in_ball.mp hv
    exact G.sample_miss chart size hr safe supp outside (len.trans small)
  have perm := Rec.Fibre.tests_perm (X := X) (Y := 0) (z := 0)
    (by positivity : 0 < 2^i.2.1.val) 0 (fun v hv => by simp only [vanish v hv,Pi.zero_apply,add_zero])
  have mem : (tests (2^i.2.1.val)).get i.2.2 X ∈ (tests (2^i.2.1.val)).map (fun F => F X) :=
    List.mem_map.mpr ⟨_,List.get_mem _ i.2.2,rfl⟩
  obtain ⟨f,hf,eq⟩ := List.mem_map.mp (perm.mem_iff.mp mem)
  have zero : (tests (2^i.2.1.val)).get i.2.2 X = 0 := eq.symm.trans (map_zero (testMap hf))
  change (√(2^i.2.1.val)/(a.b*√a.β)) • fourCoords ((tests _).get i.2.2 X) = 0
  rw [zero,map_zero,smul_zero]

end Orient.Vib.Pinned.Net

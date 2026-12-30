import Order.GroupTests
import Order.RowAverage

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

theorem local_wall_moment :
    ∃ K > 0, ∀ {b : Record} {p : Period} {y : b.Space} {l q c C t : ℝ} {F : b.Space → ℝ}
      {G : Net b p y l q} {m : ℕ} {I : Finset (TestIndex b m)} {a : Params} {n : ℕ},
      G.bounds false c C F → 0 < c → 0 < C → 0 < a.b → 0 < a.β →
      1 ≤ c*a.b^2/18432*a.β →
      (∀ w ∈ I, G.chartAt (G.root w.1) (8*2^w.2.1.val)) →
      ∀ P : MassPath (G.lattice F a n I), 0 < t →
      ∀ {M L : ℕ} {s : G.Sites} {D : Finset Lattice} {R r : ℝ},
      G.openAt s M → narrow D M → 2*R ≤ M → 4*r ≤ R →
      (∀ x ∈ Block.interior D R, ∀ i, G.ext.map i = (move G.frame x s).1 →
        ∀ j : Block.WallCode m, (2:ℝ)^j.1.val < r → (i,j) ∈ I) →
      ∀ (p₀ : Block.Frame D L) (X : InputVec b → Field L), Measurable X →
      (∀ z, ∀ v ∈ D, G.readPatch s ((flatten b).symm z) v = X z (p₀.atSite v)) →
      ∀ i, Budget (probability (P.energy t))
        (fun z => p₀.wallRows a n m R r (X z) i ^ 26) K := by
  obtain ⟨B, hB, wall⟩ := strong_wall (by decide : 26 ≠ 0)
  refine ⟨(24300:ℝ)^26 * (60*B*((8*26+4:ℕ).factorial:ℝ)*24300), by positivity, ?_⟩
  intro b p y l q c C t F G m I a n bound hc hC hb hβ rate atlas P ht
    M L s D R r openP size hr scale included p₀ X meas align i
  let h := (c+t/6)*a.b^2/18432*a.β
  have hh : 1 ≤ h := by
    unfold h
    refine rate.trans ?_
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  let Y (z : InputVec b) := Mod.pack L (X z)
  have hY : Measurable Y := (Mod.pack L).continuous.measurable.comp meas
  refine Mod.restricted_budget (a := a) (n := n) (by positivity : 0 < 60*B) hh
    Y (p₀.insideWalls R r m) hY ?_ (p₀.site i)
  intro j hj
  obtain ⟨⟨x, code⟩, mem, rfl⟩ := mem_image.mp hj
  obtain ⟨hx, hcode⟩ := mem_product.mp mem
  have small : (2:ℝ)^code.1.val < r := (mem_filter.mp hcode).2
  have room : 4*(2:ℝ)^code.1.val ≤ R :=
    (mul_le_mul_of_nonneg_left small.le (by norm_num : (0:ℝ) ≤ 4)).trans scale
  obtain ⟨j, _, mapped⟩ := mem_image.mp (openP.2 x (size.sub (mem_filter.mp hx).1))
  let cost (u : ℝ) := Radial.strength (Radial.join n) u ^ 26
  let f (d : Mod.Test code.1.val) (z : InputVec b) :=
    cost ‖G.operator a (m := m) (j, ⟨code.1, d⟩) z‖
  have each (d : Mod.Test code.1.val) :
      Budget (probability (P.energy t)) (f d) (B*exp (-h*2^code.1.val)) := by
    have live : (j, ⟨code.1, d⟩) ∈ I := included x hx j mapped ⟨code.1, d⟩ small
    have pay := wall bound hc hC hb hβ P ht _ live (atlas _ live)
    rw [neg_mul _ a.β] at pay
    exact pay
  have total : Budget (probability (P.energy t)) (fun z => ∑ d, f d z)
      (60*B*exp (-h*2^code.1.val)) := by
    refine (Budget.sum (s := univ) fun d _ => each d).mono ?_
    rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc (60:ℝ) B]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Mod.test_count code.1.val) (by positivity)
  let w := p₀.placeWall (x, code)
  have major (z : InputVec b) : Mod.strength a n w (Y z)^26 ≤ ∑ d, f d z := by
    unfold f
    rw [G.grouped_tests hb openP.1 size hr p₀ z (X z) (align z) hx mapped code.1 room cost]
    change cost ‖Mod.wallMap a (p₀.atSite x) code.1.val code.2
      ((Mod.pack L).symm (Mod.pack L (X z)))‖ ≤ _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact single_le_sum (f := fun d => cost ‖Mod.wallMap a (p₀.atSite x) code.1.val d (X z)‖)
      (fun _ _ => pow_nonneg (Radial.positive (Radial.join_mem n).2 _) 26) (mem_univ code.2)
  refine total.major ?_ major
  exact total.1.mono_nonneg
    (((Mod.strength_cont a n w).pow 26).measurable.comp hY).aestronglyMeasurable
    (.of_forall fun z => pow_nonneg (Mod.strength_nn a n w (Y z)) 26) (.of_forall major)

end Orient.Vib.Pinned.Net

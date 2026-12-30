import Order.RoutedFamily
import Order.RoutedPrice
import Order.PairExpectation
import Order.ExtraMotion

/-! Smooth comparison for a physical graph and an intrinsic graph.
All the smooth forces are tested in the same physical metric. -/
noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

variable {b : Record} {p : Period} {y : b.Space} {l q R T : ℝ}
    (G : Net b p y l q)

def pairDomain (l : ℝ) (n : ℕ) := offsets ((2:ℝ)^n/(2*l))

lemma split_motion (a : Params) (U : Correction) (θ : G.Angles) (v : Copies b) (n : ℕ)
    (big : R ≤ (2:ℝ)^n/(2*l)) (T : ℝ) :
    let A := G.toFrames θ
    let C := energyDelta A (G.lists false a U (n+1)) (G.lists true a U (n+1))
    let S := extras a p y (n+1) (G.missing v R (2^n) T) ∘ axesBack A
    let H := fun x => -(G.routedChange a θ R (pairDomain l n) x)/12
    energyDelta A (G.smoothEnergy false a U R T v n) (G.smoothEnergy true a U R T v n) =
      fun x => C x + H x - S x := by
  intro A C S H
  have e : energyDelta A (G.routedPairs false a R (G.farList R (2^n)))
      (G.routedPairs true a R (G.farList R (2^n))) = H := G.routed_eq big a θ
  rw [← e]
  funext x
  simp only [energyDelta,smoothEnergy,model,pairs,Bool.false_eq_true,↓reduceIte,
    add_zero,C,S,Function.comp_apply]
  ring

def smoothLinear (a : Params) (U : Correction) (θ : G.Angles) (R : ℝ) (n : ℕ)
    (μ : Measure (InputVec b)) :=
  (∫ z, G.driftTotal a U θ (n+1) z ∂μ)/6 +
    (∫ z, G.routedDrift a θ R (pairDomain l n) z ∂μ)/12

set_option maxHeartbeats 2000000 in
theorem smooth_motion (w : Window) (R : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ K > 0, ∀ᶠ a in table w, ∀ l ∈ interval a.w, ∀ {b : Record} {p : Period} {y : b.Space}
      {C t L : ℝ} {U : Correction} (G : Net b p y l a.analytic),
      Regular a.η L U → PlaneNorm a.η U a.normBudget →
      l ≤ 1 → l ≤ p.L → Buffered a p b y l → (b.placed p y).card = b.fixed+b.free →
      separated p a.η (b.placed p y) → b.K = univ.image (fun j => p.wrap (b.pin j)) →
      b.K.Nonempty → ∀ T ≥ (1:ℝ), ∀ (n : ℕ) (v : Copies b),
      p.L ≤ 16*2^n → R ≤ 2^n/(2*l) →
      let F := G.smoothEnergy false a U R T v n
      let H := G.smoothEnergy true a U R T v n
      ∀ {k m : ℕ} {I : Finset (TestIndex b m)},
      G.bounds false c C F → 0 < C → ∀ P : MassPath (G.lattice F a k I), 0 < t →
      ∀ θ : G.Angles, let A := G.toFrames θ
      let μ := probability (P.energy t)
      let Δ := energyDelta A F H
      Integrable (G.driftTotal a U θ (n+1)) μ ∧
      Integrable (G.routedDrift a θ R (pairDomain l n)) μ ∧
      ∃ (g : ForceFamily (P.energy t) μ) (loss : InputVec b → ℝ),
        (∀ v, g.penalty v = G.physicalCost A c t v) ∧ Integrable loss μ ∧
        (∀ z v, fderiv ℝ Δ z v ≤ g.eval z v + g.penalty v/2 + loss z) ∧
        (∫ z, Δ z ∂μ) + G.smoothLinear a U θ R n μ +
          (∫ z, loss z ∂μ) + g.expense ≤ K*(G.rotationCost θ + b.fixed) := by
  obtain ⟨B,hB,lists⟩ := correction_motion w hc
  obtain ⟨D,hD,pairs⟩ := routed_family w hc
  obtain ⟨E,hE,energies⟩ := routed_expectation w R hc
  obtain ⟨M,hM,prices⟩ := routed_price w R hc
  obtain ⟨J,hJ,shells⟩ := extra_motion w hc
  refine ⟨2*B+2*D+E+M+J,by positivity,?_⟩
  filter_upwards [lists,pairs,energies,prices,shells,half_margin w,analytic_range w,tight_range w]
    with a listCost pairCost expectation price off half small tc
  intro l mem b p y C t L U G reg norm hi low ok card sep fixed pin T hT n v width big F H k m
    I bound hC P ht θ A μ Δ
  have mar := half.2.2 l mem
  have hl : 0 < l := by linarith only [mar.gap,mar.eta]
  let V := pairDomain l n
  have nz : 0 ∉ V := by simp [V,pairDomain,offsets_iff]
  let S := G.missing v R (2^n) T
  have valid (j) (_ : j < n+1) : (S j).valid p y (T*2^j) :=
    G.missing_valid hl hi small.1 tc fixed pin card width R hT v j
  obtain ⟨ic,id,dc,g,X,pg,ix,fg,cost⟩ :=
    listCost G mar reg norm hi low ok card fixed pin bound hC P ht θ (n+1)
  obtain ⟨h,bill,ph,ev⟩ := pairCost l mem G hi low ok card fixed pin bound hC P ht θ R V nz
  obtain ⟨ih,ip,fee⟩ := expectation l mem G hi low ok card fixed pin bound hC P ht θ V nz
  obtain ⟨dh,Y,iy,fh⟩ := price l mem G hi low ok card fixed pin bound hC P ht θ V nz
  obtain ⟨dr,ir,Z,iz,fr,tail⟩ := off l mem G low ok card sep fixed pin T hT (n+1)
    S valid bound hC P ht A
  obtain ⟨u,ex,pen,add⟩ := join_forces g h
  have equal (z) : h.penalty z = g.penalty z := (ph z).trans (pg z).symm
  have priceU (z) : u.penalty z = G.physicalCost A c t z := by
    rw [pen,pg,ph]
    exact add_self_div_two _
  have split := G.split_motion a U θ v n big T
  have int : Integrable (fun z => X z+Y z+Z z) μ := (ix.add iy.1).add iz
  refine ⟨id,ip,u,_,priceU,int,?_,?_⟩
  · unfold Δ F H A
    rw [split]
    exact force_triangle g h u equal pen add dc dh dr fg
      (fun z v => by rw [ph,ev]; exact fh z v) (fun z v => by rw [pg]; exact fr z v)
  have total := force_cost cost bill fee (integral_nonneg (loss_positive g fg)) iy.2 tail
  have il : Integrable (fun z => X z+Y z) μ := ix.add iy.1
  let Q := energyDelta A (G.lists false a U (n+1)) (G.lists true a U (n+1))
  let H₀ := fun z => -(G.routedChange a θ R V z)/12
  let J₀ := extras a p y (n+1) S ∘ axesBack A
  have iq : Integrable (fun z => Q z + H₀ z) μ := ic.add ih
  have de : Δ = fun z => Q z + H₀ z - J₀ z := split
  rw [de,integral_sub iq ir,integral_add ic ih,integral_add il iz,integral_add ix iy.1,ex,
    smoothLinear]
  linarith only [total,mul_nonneg hB.le (Nat.cast_nonneg (α := ℝ) b.fixed),
    mul_nonneg hJ.le (G.rotationCost_nn θ)]

end Orient.Vib.Pinned.Net

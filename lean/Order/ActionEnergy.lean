import Order.GasEnergy
import Order.SectorPartials
import Orient.Evo.Dyn.Stage
import Order.ActionEnergyAlgebra

noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo
open Concrete

open Dyn SectorSpace in
theorem sector_borel {r : Run} {j : ℕ} {p : Period} {w : Cloud → ℝ}
    (hη : 0 < r.a.η)
    (s : ∀ k (x : Fin k → Plane) (σ : Fin k → Bits),
      (∀ i l, i ≠ l → r.a.η < sepDist p (x i) (x l)) →
      (∀ i, ∀ b ∈ σ i, b ≤ r.a.topBit j) →
      ContinuousAt (readSector p σ w) x) :
    Dyn.RealBorel (Dyn.masked r j p w) := by
  -- Enumeration distinguishes marked points already, so no positivity is needed here.
  have _ := hη
  intro α _ X m
  let D := {a | r.sectorOK j p (X a)}
  have md : MeasurableSet D := sector_meas r j p m
  change Measurable (D.indicator fun a => w (X a))
  apply masked_measurable md
  apply (m.comp (measurable_subtype_coe (p := fun a => a ∈ D))).enumerate
  intro E n x mx inj e
  have mem (a : E) (i) : x i a ∈ X a.val.val := by
    rw [e a]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  let y := fun a i => (x i a).1
  let σ := fun a i => (x i a).2
  have my : Measurable y := Measurable.of_eval fun i => (mx i).fst
  have mσ : Measurable σ := Measurable.of_eval fun i => (mx i).snd
  have sep (a : E) : y a ∈ domain r p n :=
    fun i l ne => a.val.property.1 _ (mem a i) _ (mem a l) ((inj a).ne ne)
  have col (a : E) : coloured r j (σ a) := fun i => (a.val.property.2 _ (mem a i)).2
  have eq (a : E) : w (X a.val.val) = readSector p (σ a) w (y a) := by
    have fix (i) : p.wrap (y a i) = y a i := p.wrap_of_mem (a.val.property.2 _ (mem a i)).1
    rw [readSector,e a,show (fun i => (p.wrap (y a i),σ a i)) = fun i => x i a by
      funext i; rw [fix]]
  change Measurable fun a : E => w (X a.val.val)
  simp only [eq]
  apply cases_countable (f := fun a (c : {c : Fin n → Bits // coloured r j c}) =>
    readSector p c.val w (y a)) (mσ.subtype_mk (h := col))
  intro c
  have cont : ContinuousOn (readSector p c.val w) (domain r p n) :=
    fun z hz => (s n z c.val hz c.property).continuousWithinAt
  exact (continuousOn_iff_continuous_domRestrict.mp cont).measurable.comp
    (my.subtype_mk (h := sep))

open ActionEnergy in
theorem action_energy {r : Run} {j : ℕ} {p : Period} (hη : 0 < r.a.η)
    (hi : r.Input j) (hp : r.a.minL j ≤ p.L) (large : 10 + r.a.η ≤ p.L) :
    ∃ K : ℝ, 1 ≤ K ∧
      sectorBound r j p (Dyn.masked r j p (fun X => Real.exp (-r.smooth j p X))) K ∧
      ∀ w M, sectorBound r j p w M →
      sectorBound r j p (Dyn.masked r j p (fun X => Real.exp (r.smooth j p X)*w X)) (K*M) := by
  obtain ⟨C,_,reg,op,_⟩ := gas_energy r.a.w hη
  obtain ⟨regU,_,opU⟩ := hi.1 j le_rfl
  obtain ⟨A,gas⟩ := correction hη j (b := C) large reg (by
    rintro n lo hi (_|q) hq
    · contradiction
    exact op n lo hi q hq)
  obtain ⟨B,corr⟩ := correction hη j (b := r.a.budget j) hp regU (by
    rintro n lo hi (_|q) hq
    · contradiction
    exact opU n lo hi q hq)
  let D := |-r.a.β| * A + B
  have energy : Estimates r j p (r.smooth j p) D := gas.scale_add corr (-r.a.β)
  let K := max 1 (2^7 * expCost D)
  have k : 2^7 * expCost D ≤ K := le_max_right _ _
  refine ⟨K,le_max_left _ _,energy.neg.exp.mask ?_,?_⟩
  · exact (le_mul_of_one_le_left energy.neg.exp.nonneg (by norm_num : (1:ℝ) ≤ 2^7)).trans k
  intro w M hw
  have h : Estimates r j p w M := ⟨fun X _ => hw.1 X,hw.2⟩
  exact (energy.exp.mul h).mask (mul_le_mul_of_nonneg_right k h.nonneg)

end Orient.Evo

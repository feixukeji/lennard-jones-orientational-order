import Order.DynamicStress
import Order.StressPayment

/-! Proposition 4.3. All comparisons below use the same record,
conditional law, and deleted tests. The regularization is removed at
fixed sizes. The subsequent reference-period limit also removes the
mass term from the input law. -/
noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical ENNReal
namespace Orient.Vib.Pinned
open Concrete FinVol

set_option maxHeartbeats 2200000 in
theorem comparison : Uniform D fun r B => ∀ j, r.Input j → Comparison r j B := by
  intro w
  obtain ⟨R,T,c,C,M,_,_,hc,hC,hm,base⟩ := offset_fibre w
  obtain ⟨K,stress⟩ := Net.dynamic_stress w hc
  filter_upwards [base,stress,Net.depth_cost w (fun u => |K u| * (M+1)),Mod.reference_slope w,
    domains w,free_uniform w,lemma42 w] with a energy dynamic reserve slope dom free code
  intro num val cold U hu j inp γ lo hi p b Q H piece onP ent y Y L l D₀ A skip wall finite
  let r := D.run a U
  have sp := (free num val cold U hu j inp).2
  have enc := code num val cold U hu j sp
  have mem : l ∈ interval a.w := dom.extend (ref_mem a U val j)
  have mar := dom.margin l mem
  obtain ⟨ref,card,pin,fixed,ok⟩ := Net.graph_fibre enc lo hi piece onP
  have high := (period_size (r := r) num val sp ref mar).1
  obtain ⟨G,n,v,θ,_,upper,big,bound,bal,rot,pressure⟩ :=
    energy num val cold U hu j inp γ lo hi p b Q H piece onP ent
  have approx := dynamic r rfl j inp val (show Numeric a from num).reserve sp mem high bound hC
    card pin fixed ok ref upper big θ bal
  have nn : 0 ≤ D₀ := sum_nonneg fun _ _ => by split <;> positivity
  have dn : 0 ≤ b.depth p l y := by unfold Record.depth; positivity
  have pay := stress_payment hm nn dn (Nat.cast_nonneg (α := ℝ) skip.card) rot
    (G.rotationCost_nn θ) reserve
  let α := Net.areaSlope b p y l a.analytic/6
  let V := fieldMoment (inputLaw b (G.toFrames θ) a.β Q)
  let X := H + (∫ x, r.smooth j p (b.placed p x) ∂Q) - wall.toReal
  let Z := deriv (r.site (r.zeroBit j)) l
  let E := -a.β*p.energy a.w.m a.w.n (points Y) + b.free*(r.F j l - log a.β)
  let d := D₀+b.depth p l y+skip.card
  have site : sitePart r j p b y + b.free*vibratingPart r j = E + α*Z := by
    change -a.β*p.energy a.w.m a.w.n (points Y) +
      b.free*(r.site (r.zeroBit j) l-log a.β) + l*Z/2*(A-b.free) +
      b.free*(r.F j l-r.site (r.zeroBit j) l) = E + (3*l*(A-b.free)/6)*Z
    unfold E
    ring
  have out : X ≤ E + α*deriv (r.F j) l + a.C*d + a.logErr j := by
    refine pressure_limit (Z := Z) (M := V) ?_
    intro ε he
    obtain ⟨N,limits,⟨pos,cap,cost⟩,der⟩ := (approx.and
      ((mass_payment (Vib.size num j).2.2 V he).and
        (slope num val cold U hu j inp (ε/(|α|+1)) (by positivity)))).exists
    obtain ⟨k,stage,close⟩ := ((pressure skip finite ε he).and der).exists
    obtain ⟨P⟩ := stage.1
    have original := stage.2 P _ pos cap
    have error := limits k P
    refine ⟨G.offsetMean r j θ n k (probability (P.energy (startMass N))),
      (Mod.model a N (r.zeroBit j) (a.topBit j) k l).slope / sites N, startMass N,?_,
      error.trans pay,close,cost⟩
    change X + G.offsetMean r j θ n k (probability (P.energy (startMass N))) ≤
      sitePart r j p b y + b.free*vibratingPart r j + 7*a.C/8*d + a.logErr j +
        startMass N*V + ε at original
    rwa [site] at original
  change X ≤ E + l*deriv (r.F j) l/2*(A-b.free) + a.C*d + a.logErr j
  exact out.trans_eq (by
    change E + 3*l*(A-b.free)/6*deriv (r.F j) l + a.C*d + a.logErr j = _
    ring)

end Orient.Vib.Pinned

namespace Orient
open Concrete

theorem proposition43 : Uniform D fun r B => ∀ j, r.Input j →
    FreeEnergy r j ∧ r.Spaced j ∧ Comparison r j B := by
  intro w
  filter_upwards [Vib.free_uniform w,Vib.Pinned.comparison w] with a free cmp
  intro num val cold U hu j inp
  obtain ⟨fe,sp⟩ := free num val cold U hu j inp
  exact ⟨fe,sp,cmp num val cold U hu j inp⟩

theorem vibration : Vibration D := by
  intro _ _ _ _ _ w
  filter_upwards [proposition43 w] with a work
  intro num val cold U hu _ j inp
  obtain ⟨fe,_,cmp⟩ := work num val cold U hu j inp
  exact ⟨fe,fun _ _ => cmp⟩

end Orient

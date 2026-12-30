import Order.RotationEstimate
import Order.LinearFibre

/-! Only the terms with a fixed coefficient in the argument of the
local force remain. Their expectations are under the full intrinsic
measure, independently of the deleted wall indices. -/
noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical ENNReal
namespace Orient.Vib.Pinned
open Concrete FinVol

set_option maxHeartbeats 1600000 in
theorem offset_fibre (w : Window) :
    ∃ R T c C M : ℝ, 1 ≤ R ∧ 1 ≤ T ∧ 0 < c ∧ 0 < C ∧ 0 < M ∧ ∀ᶠ a in table w,
      a ∈ D.range → a.Valid → a.Cold → ∀ U, a.Thin U →
      let r := D.run a U
      let B := D.book a U
      ∀ j, r.Input j → ∀ γ, 0 < γ → γ < 1 → ∀ p (b : Record) Q H,
      b.lift ∈ B.piece r γ j p b → OnPiece B r γ j p b Q → Entropy (b := b) Q H →
      let y := ∫ x, x ∂Q
      let l := r.spacing j
      let L := B.walls r j p b y
      let I := testsAt r j p b y
      let D₀ := deviation p l a.analytic (b.placed p y)
      ∃ (G : Net b p y l a.analytic) (n : ℕ) (v : Copies b) (θ : G.Angles),
        8*2^n ≤ p.L ∧ p.L ≤ 16*2^n ∧ R ≤ 2^n/(2*l) ∧
        G.bounds false c C (G.smoothEnergy false a (r.U j) R T v n) ∧
        G.balanced θ ∧ G.rotationCost θ ≤ M*D₀ ∧
        ∀ skip : Finset (Fin L.length), (∫⁻ x, paid b L skip x ∂Q) ≠ ⊤ →
        ∀ ε > 0, ∀ᶠ k : ℕ in atTop,
          let K := G.lattice (G.smoothEnergy false a (r.U j) R T v n) a k I
          Nonempty (MassPath K) ∧
          ∀ (P : MassPath K) t, 0 < t → t ≤ startMass (a.M j) →
            H + (∫ x, r.smooth j p (b.placed p x) ∂Q) - (∫⁻ x, paid b L skip x ∂Q).toReal +
              G.offsetMean r j θ n k (probability (P.energy t)) ≤
              sitePart r j p b y + b.free*vibratingPart r j +
              7*a.C/8*(defects r j p b y + skip.card) + a.logErr j +
              t*fieldMoment (inputLaw b (G.toFrames θ) a.β Q) + ε := by
  obtain ⟨R,T,c,C,M,hr,ht,hc,hC,hm,base⟩ := linear_fibre w
  obtain ⟨K,hk,rotation⟩ := Net.rotation_estimate w R hc
  refine ⟨R,T,c,C,M,hr,ht,hc,hC,hm,?_⟩
  filter_upwards [base,rotation,domains w,free_uniform w,lemma42 w,analytic_range w,
    Net.depth_cost w (fun _ => K*(M+1))] with a cost compare dom free code small pay
  intro num val cold U hu r B j inp γ lo hi p b Q H piece onP ent y l L I D₀
  obtain ⟨G,n,v,θ,lower,upper,big,bound,bal,rot,_,h⟩ :=
    cost num val cold U hu j inp γ lo hi p b Q H piece onP ent
  have sp := (free num val cold U hu j inp).2
  have enc := code num val cold U hu j sp
  have mem : l ∈ interval a.w := dom.extend (Set.mem_image_of_mem _ (sp.1 j le_rfl).1)
  have mar := dom.margin l mem
  have hl : 0 < l := by linarith only [mar.eta,mar.gap]
  obtain ⟨ref,card,pin,fixed,ok⟩ := Net.graph_fibre enc lo hi piece onP
  obtain ⟨_,_,_,_,sep,_⟩ := mean_geometry enc lo hi piece onP hl small.1 small.2
  obtain ⟨high,hL,_⟩ := period_size (r := r) num val sp ref mar
  have low : l ≤ p.L := by linarith only [high,hL]
  have nn : 0 ≤ D₀ := sum_nonneg fun _ _ => by split <;> positivity
  have dp : 0 ≤ b.depth p l y := by unfold Record.depth; positivity
  refine ⟨G,n,v,θ,lower,upper,big,bound,bal,rot,fun skip finite ε he => ?_⟩
  filter_upwards [h skip finite ε he] with k stage
  refine ⟨stage.1,fun P t pos cap => ?_⟩
  have angle := (compare r rfl j inp val cold.1 mem high G low ref ok card sep fixed pin T ht
    n v upper big bound hC k P pos θ).2.2.2
  have charge : K*(G.rotationCost θ+b.depth p l y) ≤ a.C/8*(defects r j p b y+skip.card) := by
    change _ ≤ a.C/8*(D₀+b.depth p l y+skip.card)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right pay (by positivity))
    linarith only [mul_le_mul_of_nonneg_left rot hk.le,mul_nonneg hk.le nn,
      mul_nonneg (mul_pos hk hm).le dp,show 0 ≤ K*(M+1)*skip.card by positivity]
  have orig := stage.2 P t pos cap
  change H + (∫ x, r.smooth j p (b.placed p x) ∂Q) - (∫⁻ x, paid b L skip x ∂Q).toReal +
    G.firstOrder r j θ R n k (probability (P.energy t)) ≤ sitePart r j p b y +
    b.free*vibratingPart r j + 3*a.C/4*(defects r j p b y + skip.card) + a.logErr j +
    t*fieldMoment (inputLaw b (G.toFrames θ) a.β Q) + ε at orig
  linarith only [orig,(abs_le.mp angle).1,charge]

end Orient.Vib.Pinned

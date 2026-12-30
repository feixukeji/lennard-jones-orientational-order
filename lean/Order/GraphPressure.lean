import Order.GraphVolume
import Order.ReferenceLimit

/-! The intrinsic contribution to Proposition 4.3. First fix a large
reference period, then remove its regularization. The resulting bound
is uniform in the small positive mass of the graph. -/
noncomputable section
open LJ Real Finset Filter MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned
open Concrete FinVol

def vibratingPart (r : Run) (j : ℕ) :=
  r.F j (r.spacing j) - r.site (r.zeroBit j) (r.spacing j)

set_option maxHeartbeats 1200000 in
theorem graph_pressure {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (R T : ℝ) :
    Uniform D fun r B => ∀ j, r.Input j → ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ p (b : Record) Q,
      b.lift ∈ B.piece r γ j p b → OnPiece B r γ j p b Q →
      let y := ∫ x, x ∂Q
      let l := r.spacing j
      ∀ (G : Net b p y l r.a.analytic) (n : ℕ) (v : Copies b), p.L ≤ 16*2^n →
      let F := G.smoothEnergy false r.a (r.U j) R T v n
      G.bounds false c C F →
      ∀ ε > 0, ∀ᶠ k : ℕ in atTop,
        let K := G.lattice F r.a k (testsAt r j p b y)
        Nonempty (MassPath K) ∧ ∀ path : MassPath K, ∀ t, 0 < t → t ≤ startMass (r.a.M j) →
          path.logZ t ≤ b.free*vibratingPart r j + r.a.C/8*b.depth p l y + r.a.logErr j + ε := by
  intro w
  filter_upwards [Net.graph_volume w hc,price_range w R,Block.trace_table w (lowCost c) 0,
    free_uniform w,lemma42 w,domains w] with a volume range costs free code dom
  intro num val cold U hu j inp γ lo hi p b Q piece onP y l G n v width F bound ε he
  let r := D.run a U
  obtain ⟨branch,sp⟩ := free num val cold U hu j inp
  have enc := code num val cold U hu j sp
  obtain ⟨ref,card,pin,fixed,ok⟩ := Net.graph_fibre enc lo hi piece onP
  have mem : l ∈ interval a.w := dom.extend (Set.mem_image_of_mem _ (sp.1 j le_rfl).1)
  have mar := dom.margin l mem
  have hl : 0 < l := by linarith only [mar.gap,mar.eta]
  have big := Net.graph_radius hl ref width (range.2.2.2.2 j).1
  obtain ⟨_,top,hm⟩ := Vib.size num j
  let η := ε/(b.free+1:ℝ)
  have small : b.free*η ≤ ε := by
    rw [show ε = (b.free+1:ℝ)*η from (mul_div_cancel₀ _ (by positivity : (b.free+1:ℝ) ≠ 0)).symm]
    exact mul_le_mul_of_nonneg_right (by linarith) (by unfold η; positivity)
  have limit := Net.reference_limit a U j branch sp (inp.1 j le_rfl).1 mar η
    (by unfold η; positivity)
  obtain ⟨L,le,approx⟩ := ((eventually_ge_atTop (a.M j)).and limit).exists
  have many : 8*2^a.topBit j ≤ L :=
    (Nat.mul_le_mul_right _ (by decide : 8 ≤ 100)).trans (top.trans le)
  have fee := Net.graph_log_cost hc (by linarith only [costs.1,cold.2.1] : lowCost c ≤ a.C)
    cold hm (le_refl (a.C/8)) (b.depth p l y) (by unfold Record.depth; positivity)
  filter_upwards [approx] with k hk
  intro K
  refine ⟨G.lattice_path bound hc hC _ _ _,fun path t ht low => ?_⟩
  have cost := volume r rfl j inp val mem bound hC path ht low card pin fixed ok ref hm width big
    L le many
  have bulk : freeLog (regularBase a (r.U j) (a.topBit j) l k (M := L)) (startMass L) ≤
      vibratingPart r j + η := hk
  refine cost.trans ?_
  change b.free * _ + a.C/8*b.depth p l y + lowCost c*(1+log (a.M j)) ≤
    b.free*vibratingPart r j + a.C/8*b.depth p l y + a.logErr j + ε
  linarith only [mul_le_mul_of_nonneg_left bulk (Nat.cast_nonneg (α := ℝ) b.free),fee,small]

end Orient.Vib.Pinned

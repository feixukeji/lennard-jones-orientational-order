import Order.FrameTest
import Order.FrameEnergy

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Block
open Concrete FinVol Cpl

theorem lifted_mass {D S : Finset Lattice} {M : ℕ} (p : Frame D M) (inc : S ⊆ D)
    {ζ : Lattice → ℝ} (one : ∀ v ∈ S, ζ v = 1) (P : Patch) :
    let W := p.extend P
    let Z := p.lift ζ • W
    let u := components D P
    let h := cutoff D ζ
    squares W = normSq u ∧ squares Z = normSq (h*u) ∧
      Swap.Str.gradient S P ≤ 6*Mod.edges Z ∧ Swap.Str.mass₂ S P ≤ normSq (h*u) := by
  intro W Z u h
  have mass : squares W = normSq u := by
    rw [p.squares (u := W) (fun _ e => p.extend_off P e), normSq]
    exact sum_congr rfl fun j _ => congrArg (fun t : ℝ => t^2) (p.at_slot P j)
  have off (i : Sites M) (e : ∀ v ∈ D, p.atSite v ≠ i) : Z i = 0 := by
    unfold Z W
    rw [Pi.smul_apply', p.extend_off P e, smul_zero]
  have cut : squares Z = normSq (h*u) := by
    rw [p.squares off, normSq]
    refine sum_congr rfl fun j _ => ?_
    have coord : W (p.atSite (slot D j).1) (slot D j).2 = u j := p.at_slot P j
    unfold Z
    rw [Pi.smul_apply', PiLp.smul_apply, smul_eq_mul, p.read ζ _ (slot_mem D j), coord,
      Pi.mul_apply]
    rfl
  let q : Frame S M := ⟨p.base, fun v hv w hw => p.fit v (inc hv) w (inc hw)⟩
  have same (v : Lattice) (hv : v ∈ S) : periodic Z q.base v = P v := by
    rw [reindex p.pos]
    change (p.lift ζ • p.extend P) (p.atSite v) = P v
    rw [Pi.smul_apply', p.read ζ v (inc hv), one v hv, one_smul, p.extend_on P (inc hv)]
  obtain ⟨small, grad⟩ := q.energy Z
  refine ⟨mass, cut, le_trans (le_of_eq ?_) grad, le_trans (le_of_eq ?_) (small.trans_eq cut)⟩
  · unfold Swap.Str.gradient
    refine sum_congr rfl fun e he => ?_
    obtain ⟨a, b⟩ := mem_filter.mp he
    rw [same _ b, same _ (mem_product.mp a).1]
  · unfold Swap.Str.mass₂
    exact sum_congr rfl fun v hv => by rw [same v hv]

end Orient.Vib.Block

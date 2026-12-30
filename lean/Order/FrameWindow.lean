import Order.KernelSize
import Order.FirstColumn
import Order.LevelGap
import Order.FrameFaces

/-! A vertex uses a normalized average of the transported first column.
The hexagonal support permits exact changes of the lattice axes. -/
noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned
open Concrete

abbrev Grid (n : ℕ) := ↥(ball (5*n))

def weights (n m : ℕ) (z : Lattice) (i : Grid n) := weight m (i.val-z)

def blend (m : ℕ) (U : Lattice → Plane) :=
  (∑ v ∈ ball m, weight m v)⁻¹ • (∑ v ∈ ball m, weight m v • U v)

def kernelCost : ℝ := 24000 + 121*(2*24000+2*121*24000^2)^2
def fitCost (C : ℝ) := 98+576*C

lemma kernelCost_pos : 0 < kernelCost := by unfold kernelCost; positivity

namespace Net
variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

abbrev Angles := Fin G.ext.layout.free → ℝ

def columns (a : G.Angles) (s : G.Sites) (v : Lattice) :=
  Fans.direction a (move G.frame v s)

def smoothColumn (a : G.Angles) (s : G.Sites) := blend (G.width s) (G.columns a s)

def smoothAngle (a : G.Angles) (i : Fin G.ext.layout.free) :=
  principalTurn (FrameAverage.unit (G.smoothColumn a (i,0))) Rigid.E

def innerRadius (s : G.Sites) := if G.width s = 1 then 0 else G.width s

lemma smooth_one (a : G.Angles) (s : G.Sites) (one : G.width s = 1) :
    G.smoothColumn a s = Fans.direction a s := by
  have zero : (0:Lattice) ∈ ball 1 := Rec.Fibre.zero_mem _
  have unit : weight 1 0 = 1 := by
    rw [weight,show hex (0:Lattice) = 0 from rfl]
    norm_num
  have other (v) (ne : v ≠ 0) : weight 1 v = 0 := by
    have pos : 1 ≤ hex v := Nat.pos_of_ne_zero fun e => ne (Rec.Fibre.hex_zero e)
    exact max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr pos))
  rw [smoothColumn,one,blend,sum_eq_single_of_mem 0 zero (fun i _ hi => other i hi),
    sum_eq_single_of_mem 0 zero (fun i _ hi => by rw [other i hi,zero_smul]),unit,
    inv_one,one_smul,one_smul,columns,move_zero]

lemma rough_field (hl : 0 < l) (hq : q ≤ 1/100) (tc : DiscCoverage q)
    (fixed : b.K = univ.image (fun i => p.wrap (b.pin i))) {C : ℝ}
    (hc : 0 < C) (rig : Rec.Fibre.Mesh.DiscreteRigidity C)
    {a : G.Angles} (ha : G.Close a) (s : G.Sites) (h : 2 ≤ G.width s) :
    ∃ z : Plane, ‖z‖ = 1 ∧ G.scatter s a z ≤ fitCost C * G.nearby s := by
  let n := 5*G.width s
  let P := latticePatch G s
  obtain ⟨θ,est⟩ := rig (2*n+1) (by omega)
    (Rec.Fibre.Mesh.window P (Rec.Fibre.Mesh.origin n))
  have f := G.column_fit hl hq tc fixed s h ha P (fun _ => rfl) θ
  have c := lattice_strain G hl hq tc fixed s h
  have loss : Rec.Fibre.Mesh.faceSum n P (Rec.Fibre.Mesh.loss (Rigid.Q θ)) ≤
      C * (288 * G.nearby s) := est.trans (mul_le_mul_of_nonneg_left c hc.le)
  refine ⟨rotP θ Rigid.E,by rw [LinearIsometryEquiv.norm_map,Rigid.norm_E],?_⟩
  unfold fitCost
  linarith only [f,loss]

lemma rough_small (s : G.Sites) :
    G.nearby s ≤ 625*(G.width s:ℝ)^2*q^2 := by
  have pos : (1:ℝ) ≤ G.width s := by exact_mod_cast G.width_pos _
  have cost (j) : G.costAt j ≤ q^2 :=
    pow_le_pow_left₀ (G.fans j.1).nonneg (G.tol j.1) 2
  have size := ball_card (12*G.width s)
  push_cast at size
  have hi : ((ball (12*G.width s)).card:ℝ) ≤ 625*(G.width s:ℝ)^2 :=
    size.trans ((pow_le_pow_left₀ (by positivity) (by linarith only [pos] :
      2*(12*(G.width s:ℝ))+1 ≤ 25*G.width s) 2).trans_eq (by ring))
  unfold nearby
  refine (sum_le_sum fun _ _ => cost _).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)

end Net
end Orient.Vib.Pinned

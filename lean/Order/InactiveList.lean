import Order.ItemCut
import Order.LocalEnergy
import Order.ReadInterior

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Block
open Concrete FinVol

theorem Frame.inactive {D : Finset Lattice} {M k : ℕ} {a : Params} {U : Correction}
    {x L R : ℝ} {ζ : Lattice → ℝ} (p : Frame D M) (m : Margin a x)
    (reg : Regular a.η L U) (h : Protected D R ζ)
    (small : ∀ b ∈ Mod.listSites (listRadius a) k, distance 0 b ≤ R)
    {i : Sites M} (out : i ∉ (interior D R).image p.atSite)
    (X Y : Field M) :
    let Z := p.lift ζ • (X-Y)
    let H := Mod.avgH (Mod.item a U x k i) X Y
    H Z Z = 0 ∧ H (X-Y) (p.lift ζ • Z) = 0 := by
  intro Z H
  let F := Mod.item a U x k i
  have sm : ContDiff ℝ 2 F := (correction_smooth m reg k i).of_le (by norm_num)
  have vanish (u v : Field M) :
      fderiv ℝ F u (p.lift ζ • v) = 0 ∧
      Mod.D₂ F u (p.lift ζ • v) (p.lift ζ • v) = 0 := by
    let T := p.lift ζ • v
    have sup : p.Supported ζ T := by
      intro j hj
      simp [T,Pi.smul_apply',hj]
    have center : T i = 0 := by
      have e := p.misses h sup out (small 0 (mem_insert_self ..))
      rwa [at_zero] at e
    have fixed : (fun t : ℝ => F (u+t • T)) = fun _ => F u := by
      funext t
      refine Mod.remainder_agree a U x k (P := relative i (u+t • T)) (Q := relative i u) ?_
      intro b hb
      have zero : relative i T b = 0 := by
        rw [relative,p.misses h sup out (small b hb),center,sub_zero]
      rw [Mod.relative_line,zero,smul_zero,add_zero]
    have along := Mod.Line.along (sm.contDiffAt (x := u)) T
    rw [fixed] at along
    exact ⟨along.first.unique (Mod.Line.const _).first,along.second.unique (Mod.Line.const _).second⟩
  have diag : H Z Z ∈ Set.Icc (0:ℝ) 0 := by
    apply Mod.avgH_bounds sm
    intro t _
    rw [(vanish (Mod.line X Y t) (X-Y)).2]
    exact ⟨le_rfl,le_rfl⟩
  refine ⟨le_antisymm diag.2 diag.1,(Mod.avgH_drive sm X Y (p.lift ζ • Z)).trans ?_⟩
  rw [(vanish X Z).1,(vanish Y Z).1,sub_zero]

end Orient.Vib.Block

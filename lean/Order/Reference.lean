import SunHu.StaticBound
import SunHu.SharpMinor
import SunHu.DefFaces
import Order.Gibbs
import Order.Star

/-! Sharp minorants, the density lower bound, and the squared strain
estimate at the unperturbed spacing. -/
open LJ LJ.Low LJ.LowStatement Set MeasureTheory Filter
noncomputable section
namespace Orient
open SunHu

theorem reference_pairs (p : Powers) : Nonempty (Thermal.Pairs p) := by
  obtain ⟨P,z⟩ := exists_spair_opt p.n_gt p.hm
  obtain ⟨c,cp,b⟩ := isCfg_free p.n_gt p.hm P z
  refine ⟨⟨P,z,c,cp,?_,?_⟩⟩
  · intro X
    have m := b X.card (fun i => (X.equivFin.symm i).val)
      (Subtype.val_injective.comp X.equivFin.symm.injective)
    have r : Set.range (fun i => (X.equivFin.symm i).val) = (X : Set Plane) := by
      ext y
      exact ⟨by rintro ⟨i,rfl⟩; exact (X.equivFin.symm i).property,
        fun e => ⟨X.equivFin ⟨y,e⟩,by simp⟩⟩
    rw [r,Gen.excess,← HF_energy p.n_gt p.hm] at m
    rw [EF_HF,← HF_comp _ _ X.equivFin.symm]
    exact m
  · intro t h
    have f := (Thermal.stretch_le p one_pos h.le).trans_eq (Thermal.stretch_one p)
    have v : p.ell t ≤ p.a := mul_le_of_le_one_right p.a_pos.le f
    exact (exists_spair p.n_gt p.hm (p.ell_pos (zero_lt_one.trans h)) v).some

theorem minorant (p : Powers) : Nonempty (Defect.Kernel.Minor p) :=
  Defect.Kernel.minor_of_pure Gen.pureMinorants p

theorem starEstimate : StarEstimate := by
  intro w
  let p : Powers := ⟨w.m,w.n,w.hn,w.hm⟩
  have e : p.e < w.lo := w.he
  obtain ⟨ρ,hρ,hD⟩ := Droplet.density_lower e
  obtain ⟨K,hK,hS⟩ := Thermal.static (reference_pairs p).some e w.hi_ge
  obtain ⟨B,hB⟩ := eventually_atTop.mp ((hD.and hS).and (eventually_gt_atTop (0:ℝ)))
  refine ⟨1/100,by norm_num,fun q hq ht => ⟨ρ,K,max B 1,hρ,hK,
    lt_max_of_lt_right one_pos,?_⟩⟩
  intro β hβ t hit P hg
  obtain ⟨⟨d,s⟩,hb⟩ := hB β ((le_max_left _ _).trans hβ)
  have g := (gibbs_iff w.hn w.hm hb).mp hg
  have st := Exp.gibbsStationary _ _ _ _ p.n_gt p.hm hb P hg
  have ts := Cutoff.stationary_tail (p := p) g st hb
  have he := spacing_eq p hit.1
  have hp : 0 < Exp.ell w.m w.n t := he ▸ p.spacing_pos _
  constructor
  · rw [← particle_count]
    exact d _ hit.2.1 P g ts
  · simp_rw [error_eq hp ht]
    have b := s _ hit.2 q ⟨hq.le,by linarith⟩ P g st
    rw [he] at b
    exact b

end Orient

import Order.TrialBase
import Order.IdealTrialLaw

noncomputable section
open LJ MeasureTheory Real
open scoped Classical ENNReal
namespace Orient.Swap.Str
open Concrete

theorem ideal_trial {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel}
    {c K : ℝ} (ctx : End.Context a U j p q ν) (sm : Evo.Low.Small a) (fine : Evo.Low.Fine a)
    (large : 16*a.scale j ≤ a.R j) (nn : 0 ≤ size a j)
    (meas : Measurable (seamCost (run a U) j p q ν false true))
    (sel : idealSelection (run a U) j c K) :
    let r := run a U
    ∃ Y : SeamLaw r j p q ν false true,
      (∀ᵐ z ∂Y.law, freshSeam r j p q ν K (seamRead r j p q ν false true z)) ∧
      (∀ m n both (F : Coordinates a j (m+1) both),
        strips (a.R j) (m+1) both ⊆ region (a.R j) n → ∀ B ∈ F.blocks,
          (∫ z, ‖mean B z‖^2 ∂Y.read n) ≤ a.β*a.lam^2*(1+(↑(m+1:ℕ):ℝ))) ∧
      ∀ (X : SeamLaw r j p q ν true false) n,
        ∃ B : Reference (pairLaws X Y n) c (logZ (r.ideal j)), B.value ≤ Y.score ∧
           ∀ Z : SeamLaw r j p q ν false true, Z.read n = X.read n →
             ∃ O : Complete B, Z.score ≤ O.value := by
  intro r
  obtain ⟨hm,d,T,J,G,I,A,pos,vol,hZ,supp,energy,read,good⟩ := sel
  have sample (x) (hx : x ∈ A) :=
    ideal_sample (a := a) (U := U) (j := j) (p := p) (q := q) (ν := ν)
      ctx.num ctx.valid ctx.cold sm fine ctx.spaced ctx.ref ctx.angle_eq hm large T
      supp energy read good hx
  obtain ⟨Y,fresh,project,score⟩ := IdealTrial.input (r := r) (I := I) (K := K)
    hm pos vol read good.1 good.2.1 meas sample
  refine ⟨Y,fresh,?_,?_⟩
  · intro m n both F sub B hB
    rw [project]
    exact good.2.2.2 m n both F sub B hB
  intro X n
  let L := pairLaws X Y n
  have marg : (ProbabilityTheory.cond G.P A).map (cut (region (a.R j) n) ∘ I.read) =
      L.ideal := (project n).symm
  change G.Z = logZ (r.ideal j) at hZ
  rw [← hZ]
  refine ⟨I.reference L good.1 good.2.1 marg,?_,?_⟩
  · exact ((IdealTrial.reference_value (r := r) I L good.1 good.2.1 marg).trans score.symm).le
  intro Z eq
  have hb : 0 < a.b := ctx.valid.2.2.2.2.2.2.2.1
  obtain ⟨O,value⟩ := IdealTrial.output (r := r) (I := I) hm pos vol read L good.1 good.2.1
    marg Z eq (IdealTrial.encode_lp T nn Z)
    (Z.support.mono fun z hz => IdealTrial.encode_cost (a := a) (U := U) (j := j)
      (p := p) (q := q) (ν := ν) hb supp energy z hz)
  exact ⟨O,value.le⟩

end Orient.Swap.Str

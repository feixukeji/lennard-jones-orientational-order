import Order.ListCancellation
import Order.ShieldRegular

noncomputable section
open LJ hiding phi
open Finset Real
namespace Orient.Vib.Mod
open Concrete FinVol

def partList (a : Params) (U : Correction) (k : ℕ) {M : ℕ} (i : Sites M) (y : ℝ × Field M) :=
  terms a U y.1 k - shielded a U y.1 k (relative i y.2)

def totalList (a : Params) (U : Correction) {M : ℕ} (y : ℝ × Field M) :=
  ∑ k ∈ levels a M, ∑ i, partList a U k i y

variable {a : Params} {U : Correction} {L x : ℝ} {M : ℕ}

lemma totalList_eq (m : Margin a x) (reg : Regular a.η L U) (hm : 0 < M) (u : Field M) :
    lists a U x u = totalList a U (x,u) := by
  refine sum_congr rfl fun k _ => ?_
  let G := fun i => deriv (fun t : ℝ => phi U (offsets (listRadius a*2^k)) k
    (triPoint x+t • relative i u)) 0
  have h : ∑ i, G i = 0 := linear_cancel m reg hm k u
  have eq (i : Sites M) : item a U x k i u =
      partList a U k i (x,u) + (√a.β)⁻¹*G i := by
    simp only [item,remainder,partList,terms,shielded,G,zero_smul,add_zero]
    ring
  simp only [eq,sum_add_distrib,← mul_sum,h,mul_zero,add_zero]

lemma regular_term (m : Margin a x) (reg : Regular a.η L U) (k : ℕ) :
    ContDiffAt ℝ 2 (fun y => terms a U y k) x := by
  have zero (y : ℝ) : triPoint y 0 = 0 := triPoint_zero y
  have sm (v) : ContDiffAt ℝ 6 (fun y => triPoint y v) x := by
    rw [show (fun y => triPoint y v) = (fun y : ℝ => y • triPoint 1 v)
      from funext fun _ => Local.triPoint_smul _ _]
    exact contDiffAt_id.smul contDiffAt_const
  exact (phi_smooth reg m.eta.le zero (by simp [offsets_iff]) (m.apart _) sm k).of_le
    (by norm_num)

lemma joint_list (m : Margin a x) (reg : Regular a.η L U) (k : ℕ) (i : Sites M) (u : Field M) :
    ContDiffAt ℝ 2 (partList a U k i) (x,u) := by
  have e : ContDiffAt ℝ 2 (fun y : ℝ × Field M => terms a U y.1 k) (x,u) :=
    (regular_term m reg k).comp (x,u) (f := Prod.fst) contDiffAt_fst
  exact e.sub (joint_shield m reg k i u)

lemma joint_total (m : Margin a x) (reg : Regular a.η L U) (u : Field M) :
    ContDiffAt ℝ 2 (totalList a U) (x,u) :=
  ContDiffAt.sum fun k _ => ContDiffAt.sum fun i _ => joint_list m reg k i u

end Orient.Vib.Mod

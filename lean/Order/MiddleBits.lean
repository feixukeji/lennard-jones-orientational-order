import Order.AnnulusChart
import Order.AnnulusGate
import Order.MiddleTotals

noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Swap.Str
open Concrete

def rootBit (r : Run) (j : ℕ) (p : Period) (ν : Channel) (e : Seam) (v : Lattice) :=
  let Y := seamField r j p ν e
  let X := End.sites Y (Ring (r.a.R j))
  ∑ k ∈ range (r.a.topBit j+1),
    log (End.siteBit r.a (r.spacing (birth r.a k)) k ↑(X.image Prod.fst) (Y v) ∅)

theorem middle_bits {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel}
    {e : Seam} (c : End.Context a U j p q ν) (rs : RefillScale a)
    (d : a.c ∈ Set.Ioc (0:ℝ) (1/100)) (ht : a.τ ≤ 1/1000)
    (he : e ∈ (run a U).seams j p ν)
    (inj : Set.InjOn (seamField (run a U) j p ν e) ↑(Ring (a.R j)))
    (feas : MidFeasible (run a U) j p ν e) :
    let r := run a U
    let X := End.sites (seamField r j p ν e) (Ring (a.R j))
    End.bitPlane r j X + barriers r j p ν e.field =
      ∑ v ∈ (Ring (a.R j) \ midSet (a.R j)), rootBit r j p ν e v := by
  intro r X
  let Y := seamField r j p ν e
  have all : End.bitPlane r j X = ∑ v ∈ Ring (a.R j), rootBit r j p ν e v := by
    unfold End.bitPlane X End.sites
    rw [sum_image (fun _ hv _ hw eq => inj hv hw (congrArg Prod.fst eq))]
    rfl
  obtain ⟨total,strict⟩ := middle_totals rs c.num feas
  have sub : midSet (a.R j) ⊆ Ring (a.R j) := by
    intro v hv
    obtain ⟨_,lo,hi⟩ := mem_filter.mp hv
    exact annulus_mem.mpr ⟨by omega,by omega⟩
  have cancel (v) (hv : v ∈ midSet (a.R j)) :
      rootBit r j p ν e v = -rootW a j e.field v := by
    have mid : midRoot (a.R j) v := (mem_filter.mp hv).2
    change (∑ k ∈ range (a.topBit j+1),
      log (End.siteBit a (r.spacing (birth a k)) k ↑(X.image Prod.fst) (Y v) ∅)) = _
    rw [rootW,← sum_neg_distrib]
    refine sum_congr rfl fun k hk => ?_
    have level := Nat.le_of_lt_succ (mem_range.mp hk)
    have born : birth a k ≤ j := by
      unfold birth
      split
      · exact Nat.find_min' _ level
      exact Nat.zero_le _
    have chart := annulus_chart c.toBandSize c.cold c.test c.valid d c.spaced he inj mid level
    have eq : scaled a e.field v k =
        (lengths (fun w => Y (v+w)) 0 k).map (fun t => √(2^k)*t/a.b) := by
      rw [scaled_physical (j := j) (r.spacing j) p ν]
      simp only [lengths,zero_add]
      rfl
    rw [eq]
    refine annulus_gate (spacing_range c.valid c.spaced born).1 c.test.τ.1 ht chart ?_
    rw [← eq]
    exact strict v mid k level
  rw [all,total,sum_sdiff_eq_sub sub,sum_congr rfl cancel,sum_neg_distrib,sub_neg_eq_add]

end Orient.Swap.Str

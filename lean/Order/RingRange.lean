import Order.RingMargin
import Order.OldRegularity

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Rec
open Concrete

def ringZone (R : ℕ) (v : Lattice) := R ≤ 2*rad v ∧ rad v ≤ 7*R

private lemma rad_shift_ball (v : Lattice) {z : Lattice} {n : ℕ} (hz : z ∈ ball n) :
    rad v ≤ rad (v+z)+n ∧ rad (v+z) ≤ rad v+n := by
  have h : rad z ≤ n := (le_max_left _ _).trans (Fibre.in_ball.mp hz)
  simp only [rad,Prod.fst_add,Prod.snd_add] at h ⊢
  omega

theorem ring_range {a : Params} {i : ℕ} {v : Lattice} (hr : LargeR a)
    (hv : v ∈ patch (a.R i) true) {k : ℕ} (hk : k ≤ a.topBit i)
    {z : Lattice} (hz : z ∈ ball (4*2^k+1)) : ringZone (a.R i) (v+z) := by
  have bounds : 3*a.R i ≤ 4*rad v ∧ 4*rad v ≤ 25*a.R i := (mem_filter.mp hv).2
  have shift := rad_shift_ball v hz
  have scale := small_bit hr hk
  have pos : 0 < (2:ℕ)^k := by positivity
  unfold ringZone
  omega

theorem edge_inside {a : Params} {i : ℕ} {v : Lattice} (hr : LargeR a)
    (lo : 9*a.R i ≤ 10*(rad v+1)) (hi : 10*rad v ≤ 61*a.R i+10)
    {z : Lattice} (hz : z ∈ ball (2*2^(a.topBit i))) : v+z ∈ patch (a.R i) true := by
  have shift := rad_shift_ball v hz
  have scale := small_bit hr (le_refl (a.topBit i))
  have pos : 0 < (2:ℕ)^(a.topBit i) := by positivity
  apply Swap.in_patch <;> omega

theorem margin_inside {a : Params} {i : ℕ} {v : Lattice} (hr : LargeR a)
    (lo : 2*a.R i ≤ rad v) (hi : 4*rad v ≤ 23*a.R i)
    {k : ℕ} (hk : k ≤ a.topBit i) {z : Lattice} (hz : z ∈ ball (4*2^k)) :
    v+z ∈ patch (a.R i) true := by
  have shift := rad_shift_ball v hz
  have scale := small_bit hr hk
  apply Swap.in_patch <;> omega

end Orient.Rec

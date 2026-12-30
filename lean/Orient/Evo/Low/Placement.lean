import Orient.Evo.Low.Lattice
import Orient.Evo.Low.Center
import Orient.Evo.Attempt

noncomputable section
open LJ LJ.Local Set Filter Topology
open scoped Classical ENNReal Fin.CommRing
namespace Orient.Evo.Low
open Concrete

variable {M : ℕ} [NeZero M] {u : Field M} {B : ℝ}

lemma short_pin {R : ℕ} (h : Edges u B) (b : 0 ≤ B) (hp : (pinSet R M).Nonempty)
    (hn : u ∈ nearPin R M) (i : Site M) : ‖u i‖ < 2*M*B + 8 := by
  let P := pinSet R M
  have c : (0:ℝ) < P.card := by exact_mod_cast Finset.card_pos.mpr hp
  have e : (P.card:ℝ) • (u i - center R u) = ∑ k ∈ P, (u i-u k) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,← Nat.cast_smul_eq_nsmul ℝ,smul_sub,
      center,smul_inv_smul₀ c.ne']
  have t := (norm_sum_le P (fun k => u i-u k)).trans
    (Finset.sum_le_sum fun k _ => h.diam b i k)
  rw [← e,norm_smul,Real.norm_natCast,Finset.sum_const,nsmul_eq_mul] at t
  exact (norm_le_norm_sub_add _ (center R u)).trans_lt
    (add_lt_add_of_le_of_lt ((mul_le_mul_iff_right₀ c).mp t) hn)

lemma norm_one (v : Lattice) (hv : v ≠ 0) : 1 ≤ ‖triPoint 1 v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_triPoint_sq,one_pow,one_mul]
  exact one_le_hexNat ⟨_,hv⟩

lemma norm_scaled {l : ℝ} (hl : 0 ≤ l) (v : Lattice) :
    ‖triPoint l v‖ = l * ‖triPoint 1 v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_triPoint_sq,mul_pow,norm_triPoint_sq,one_pow,one_mul]

variable {r : Run} {j : ℕ} {p : Period}

def placeField (r : Run) (j : ℕ) (p : Period) (u : Field (r.a.M j)) (x : Plane) :=
  positions r.a.β p.angle (nominal r j p) (fun i => u i+x)

lemma shift_lattice (ref : r.reference j p) (v : Lattice) :
    p.shift v = rotP p.angle (triPoint (r.spacing j) (r.a.M j • v)) := by
  rw [Period.shift,ref]
  congr 1
  ext i
  fin_cases i <;> simp [triPoint,nsmul_eq_mul] <;> ring

lemma shifted (ref : r.reference j p) (u : Field (r.a.M j)) (x : Plane)
    (i k : Index r j) (v : Lattice) :
    placeField r j p u x i - placeField r j p u x k + p.shift v =
      rotP p.angle (triPoint (r.spacing j) (repIdx i-repIdx k+r.a.M j • v) +
        (Real.sqrt r.a.β)⁻¹ • (u i-u k)) := by
  have t (l : ℝ) (v w : Lattice) : triPoint l (v+w) = triPoint l v + triPoint l w := by
    ext i
    fin_cases i <;> simp [triPoint] <;> ring
  rw [shift_lattice ref,t,← triPoint_sub]
  simp only [placeField,positions,nominal,repIdx,map_add,map_sub,map_smul]
  module

lemma delta_lower [NeZero (r.a.M j)] (ref : r.reference j p) (β : 0 < r.a.β)
    (η : 0 < r.a.η) (l : 4*r.a.η ≤ r.spacing j)
    {u : Field (r.a.M j)} (h : Edges u B) (b : 0 ≤ B)
    (sm : B ≤ Real.sqrt r.a.β * (r.a.η/3)) (x : Plane)
    {i k : Index r j} (ne : i ≠ k) (v : Lattice) :
    2*r.a.η ≤ ‖placeField r j p u x i - placeField r j p u x k + p.shift v‖ := by
  let w := repIdx i-repIdx k+r.a.M j • v
  have a : red (r.a.M j) (repIdx k+w) = i := by
    rw [show repIdx k+w = repIdx i+r.a.M j • v by unfold w; abel,
      red_add,red_rep,red_mul,add_zero]
  have nw : w ≠ 0 := fun e => ne (by rw [e,add_zero,red_rep] at a; exact a.symm)
  have d := h.delta (repIdx k) w
  rw [a,red_rep] at d
  have s := d.trans (mul_le_mul (coords w) sm b (by positivity))
  have q : ‖(Real.sqrt r.a.β)⁻¹ • (u i-u k)‖ ≤ 2 * ‖triPoint 1 w‖ * (r.a.η/3) := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)]
    linarith
  rw [shifted ref,LinearIsometryEquiv.norm_map]
  have t := norm_sub_le (triPoint (r.spacing j) w + (Real.sqrt r.a.β)⁻¹ • (u i-u k))
    ((Real.sqrt r.a.β)⁻¹ • (u i-u k))
  rw [add_sub_cancel_right,norm_scaled (by linarith : 0 ≤ r.spacing j)] at t
  change 2*r.a.η ≤ ‖triPoint (r.spacing j) w + _‖
  linarith [mul_le_mul_of_nonneg_right l (norm_nonneg (triPoint 1 w)),
    mul_le_mul_of_nonneg_left (norm_one w nw) η.le]

end Orient.Evo.Low

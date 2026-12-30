import Order.GraphTail

/-! Choose the depth factor after the deep-wall parameter. Neither
depends on the period, the regularization or the chemical potential. -/
noncomputable section
open LJ Real Finset Filter
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

variable {b : Record} {p : Period} {y : b.Space} {l q A : ℝ}
    {G : Net b p y l q} {s : G.Sites} {D : Finset Lattice} {M N n : ℕ}

lemma depth_tests {r : Run} {j : ℕ} {G : Net b p y (r.spacing j) q} {s : G.Sites}
    (hl : 0 < r.spacing j) (pin : b.K.Nonempty) (size : narrow D N)
    (deep : (150+r.a.deepFactor)*N ≤ G.distance s) (ge : 0 ≤ r.a.deepFactor)
    {u : ℝ} (small : u ≤ N) (R : ℝ) :
    G.allTests s D R u (testsAt r j p b y) := by
  intro x hx i mapx d short
  have near := (abs_le.mp (G.distance_gap hl pin s x)).1
  have len : 2*(hex x:ℝ) ≤ N := by exact_mod_cast size x (mem_filter.mp hx).1
  have high : r.a.deepFactor*2^d.1.val ≤ G.distance (move G.frame x s) := by
    linarith only [near,len,deep,mul_le_mul_of_nonneg_left (short.le.trans small) ge,
      Nat.cast_nonneg (α := ℝ) N]
  rw [distance,← mapx,G.ext.positions] at high
  refine mem_filter.mpr ⟨mem_univ _,Nat.le_of_lt_succ d.1.isLt,fun z hz => ?_⟩
  exact (le_div_iff₀ hl).mp (high.trans
    (div_le_div_of_nonneg_right (ciInf_le (Finite.bddBelow_range _) (⟨z,hz⟩ : ↥b.K)) hl.le))

def depthFactor (w : Window) (u : ℝ) := 16*(150+u+64/baseLength w)

lemma depthFactor_large (w : Window) {u : ℝ} (hu : 0 ≤ u) :
    16*(150+u) ≤ depthFactor w u ∧ 16*(64/baseLength w) ≤ depthFactor w u := by
  have := base_pos w
  unfold depthFactor
  constructor <;> linarith only [hu,show 0 < 64/baseLength w by positivity]

lemma tile_room {w : Window} {u : ℝ} {k : ℕ} (hl : 0 < l) (low : baseLength w ≤ l)
    (hp : p.L = M*l) (width : p.L ≤ 16*2^n)
    (pin : b.K.Nonempty) (fixed : b.K = univ.image (fun i => p.wrap (b.pin i)))
    (hu : 0 ≤ u) (hs : s ∈ G.fringe (depthFactor w u) k) (hk : k ≠ 0) :
    let N := (16:ℕ)^(k+1)
    (150+u)*N ≤ G.distance s ∧ G.distance s ≤ (depthFactor w u+4)*N ∧
    N ≤ M ∧ (N:ℝ) ≤ 2^n ∧ (N:ℝ) ≤ 2^n/(2*l) := by
  intro N
  obtain ⟨_,lo,hi⟩ := (G.fringe_iff _ _ _).mp hs
  have deep := lo.resolve_left hk
  have large : G.distance s ≤ 2*M := (depth_upper hl hp pin fixed _).2
  obtain ⟨a,b⟩ := depthFactor_large w hu
  have hN : (N:ℝ) = 16*16^k := by simp [N,pow_succ']
  have level : (150+u)*N ≤ G.distance s := by
    rw [hN,mul_left_comm,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right a (by positivity)).trans deep
  have small : (64/baseLength w)*N ≤ G.distance s := by
    rw [hN,mul_left_comm,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right b (by positivity)).trans deep
  have step : 150*(N:ℝ) ≤ 2*M := by
    linarith only [level,large,mul_nonneg hu (Nat.cast_nonneg (α := ℝ) N)]
  have bound := base_pos w
  have abs : 64*N ≤ 2*M*baseLength w := by
    rw [div_mul_eq_mul_div] at small
    exact (div_le_iff₀ bound).mp (small.trans large)
  have period := mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ 2*(M:ℝ))
  have coord := mul_le_mul_of_nonneg_right step hl.le
  refine ⟨level,by simpa only [N,Nat.cast_pow,Nat.cast_ofNat] using hi.le,?_,?_,?_⟩
  · exact_mod_cast (show (N:ℝ) ≤ M by linarith only [step,Nat.cast_nonneg (α := ℝ) N])
  · linarith only [abs,period,hp,width,Nat.cast_nonneg (α := ℝ) N]
  rw [le_div_iff₀ (by positivity)]
  linarith only [coord,hp,width,mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hl.le]

lemma depth_cost (w : Window) (B : ℝ → ℝ) : ∀ᶠ a in table w, B a.deepFactor ≤ a.C/8 := by
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
  have cost : ∀ᶠ h in knobs 26, 8*B (h 6) ≤ h 23 := by
    apply eventually_bind.mpr
    apply eventually_bind.mpr
    apply eventually_bind.mpr
    exact .of_forall fun h => by
      apply eventually_map.mpr
      filter_upwards [eventually_ge_atTop (8*B (h 6))] with x hx
      refine eventually_map.mpr (.of_forall fun y => eventually_map.mpr (.of_forall fun z => ?_))
      simpa [Function.update] using hx
  filter_upwards [cost] with h hh
  refine .of_forall fun _ _ _ => ?_
  change B (h 6) ≤ h 23/8
  linarith only [hh]

end Orient.Vib.Pinned.Net

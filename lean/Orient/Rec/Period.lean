import Orient.Evo.Period
import LJLocal.Packing

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Period
variable (p : Period)

def u (x : Plane) := let y := (rotP p.angle).symm x; y 0 - y 1 / Real.sqrt 3
def v (x : Plane) := let y := (rotP p.angle).symm x; 2*y 1 / Real.sqrt 3

lemma uv_sub (x y : Plane) :
    p.u (x-y) = p.u x-p.u y ∧ p.v (x-y) = p.v x-p.v y := by
  simp only [u,v,map_sub,PiLp.sub_apply]
  constructor <;> ring

lemma uv_shift (x : Plane) (i : Lattice) :
    p.u (x+p.shift i) = p.u x + i.1*p.L ∧ p.v (x+p.shift i) = p.v x + i.2*p.L := by
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  simp [u,v,shift,triPoint]
  constructor <;> field_simp
  all_goals ring

lemma expand (x : Plane) :
    x = (p.u x / p.L) • p.shift (1,0) + (p.v x / p.L) • p.shift (0,1) := by
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have hl := p.pos.ne'
  apply (rotP p.angle).symm.injective
  apply plane_ext <;> simp [u,v,shift,triPoint] <;> field_simp
  all_goals ring

lemma mem_iff (x : Plane) :
    x ∈ p.domain ↔ p.u x / p.L ∈ Ico (0:ℝ) 1 ∧ p.v x / p.L ∈ Ico (0:ℝ) 1 := by
  refine ⟨?_,fun h => ⟨_,h.1,_,h.2,p.expand x⟩⟩
  rintro ⟨a,ha,b,hb,rfl⟩
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have hl := p.pos.ne'
  convert And.intro ha hb using 2 <;> simp [u,v,shift,triPoint] <;> field_simp
  all_goals ring

lemma wrap_shift {x : Plane} (hx : x ∈ p.domain) (i : Lattice) :
    p.wrap (x+p.shift i) = x := by
  obtain ⟨hy,k,he⟩ := p.wrap_spec (x+p.shift i)
  have uniq {a b : ℝ} (ha : a/p.L ∈ Ico (0:ℝ) 1) (hb : b/p.L ∈ Ico (0:ℝ) 1)
      {m n : ℤ} (e : a+m*p.L = b+n*p.L) : m = n := by
    have t := congrArg (· / p.L) e
    simp only [add_div,mul_div_cancel_right₀ _ p.pos.ne'] at t
    have hm : (m:ℝ) < n+1 := by linarith [ha.1,hb.2]
    have hn : (n:ℝ) < m+1 := by linarith [hb.1,ha.2]
    norm_cast at hm hn
    omega
  have hu := congrArg p.u he
  have hv := congrArg p.v he
  rw [(p.uv_shift _ _).1,(p.uv_shift _ k).1] at hu
  rw [(p.uv_shift _ _).2,(p.uv_shift _ k).2] at hv
  have H := (p.mem_iff x).mp hx
  have G := (p.mem_iff _).mp hy
  have e : i = k := Prod.ext (uniq H.1 G.1 hu) (uniq H.2 G.2 hv)
  subst k
  exact (add_right_cancel he).symm

lemma wrap_eq {x : Plane} (hx : x ∈ p.domain) : p.wrap x = x := by
  simpa using p.wrap_shift hx 0

lemma norm_uv (x : Plane) : ‖x‖ ≤ |p.u x| + |p.v x| := by
  have A : ‖p.shift (1,0)‖ = p.L := by
    apply (pow_left_inj₀ (norm_nonneg _) p.pos.le two_ne_zero).mp
    simp [shift,triPoint,norm_sq_coord]
  have B : ‖p.shift (0,1)‖ = p.L := by
    apply (pow_left_inj₀ (norm_nonneg _) p.pos.le two_ne_zero).mp
    simp [shift,triPoint,norm_sq_coord,mul_pow,div_pow,Real.sq_sqrt]
    ring
  conv_lhs => rw [p.expand x]
  refine (norm_add_le _ _).trans ?_
  simp [norm_smul,A,B,Real.norm_eq_abs,abs_of_pos p.pos,p.pos.ne']

lemma same_cell {k : ℕ} (hk : 0 < k) {x y : Plane}
    (h : Record.cellIndex p k x = Record.cellIndex p k y) :
    ‖x-y‖ ≤ 2 * (p.L / k) := by
  have aux {a b : ℝ} (e : ⌊k*a/p.L⌋ = ⌊k*b/p.L⌋) : |a-b| ≤ p.L/k := by
    have z := (Int.abs_sub_lt_one_of_floor_eq_floor e).le
    rw [← sub_div,← mul_sub,abs_div,abs_mul,abs_of_pos p.pos,
      abs_of_nonneg (Nat.cast_nonneg _),div_le_one p.pos,mul_comm] at z
    exact (le_div_iff₀ (by positivity)).mpr z
  refine (p.norm_uv _).trans ?_
  rw [(p.uv_sub _ _).1,(p.uv_sub _ _).2,two_mul]
  exact add_le_add (aux (congrArg Prod.fst h)) (aux (congrArg Prod.snd h))

lemma sep_nonneg (x y : Plane) : 0 ≤ sepDist p x y :=
  Real.iInf_nonneg fun _ => norm_nonneg _

lemma sep_le_norm (x y : Plane) : sepDist p x y ≤ ‖x-y‖ := by simpa using p.sep_le x y 0

@[simp] lemma sep_self (x : Plane) : sepDist p x x = 0 :=
  le_antisymm (by simpa using p.sep_le_norm x x) (p.sep_nonneg _ _)

lemma sep_approx {x y : Plane} {a : ℝ} (h : sepDist p x y < a) :
    ∃ i, ‖x-y+p.shift i‖ < a :=
  (ciInf_lt_iff ⟨0,by rintro _ ⟨_,rfl⟩; exact norm_nonneg _⟩).mp h

lemma sep_symm (x y : Plane) : sepDist p x y = sepDist p y x := by
  have le (a b) : sepDist p a b ≤ sepDist p b a := by
    apply le_ciInf
    intro i
    have h := p.sep_le a b (-i)
    rw [p.shift_neg,← norm_neg,show -(a-b+ -p.shift i) = b-a+p.shift i by abel] at h
    exact h
  exact le_antisymm (le _ _) (le _ _)

lemma sep_triangle (x y z : Plane) : sepDist p x z ≤ sepDist p x y + sepDist p y z := by
  rw [← sub_le_iff_le_add]
  apply le_ciInf
  intro i
  rw [sub_le_iff_le_add,← sub_le_iff_le_add']
  apply le_ciInf
  intro k
  rw [sub_le_iff_le_add']
  have h := p.sep_le x z (i+k)
  rw [p.shift_add,show x-z+(p.shift i+p.shift k) = x-y+p.shift i+(y-z+p.shift k) by abel] at h
  exact h.trans (norm_add_le _ _)

lemma sep_shift (x y : Plane) (i k : Lattice) :
    sepDist p (x+p.shift i) (y+p.shift k) = sepDist p x y := by
  have he (z : Plane) (a : Lattice) : sepDist p (z+p.shift a) z = 0 := by
    apply le_antisymm _ (p.sep_nonneg _ _)
    simpa [shift_neg] using p.sep_le (z+p.shift a) z (-a)
  apply le_antisymm
  · have h := p.sep_triangle (x+p.shift i) x (y+p.shift k)
    rw [he,zero_add] at h
    exact h.trans (by simpa [p.sep_symm y (y+p.shift k),he] using p.sep_triangle x y (y+p.shift k))
  have h := p.sep_triangle x (x+p.shift i) y
  rw [p.sep_symm x (x+p.shift i),he,zero_add] at h
  exact h.trans (by simpa [he] using p.sep_triangle (x+p.shift i) (y+p.shift k) y)

lemma sep_wrap (x y : Plane) : sepDist p (p.wrap x) (p.wrap y) = sepDist p x y := by
  obtain ⟨i,hi⟩ := (p.wrap_spec x).2
  obtain ⟨k,hk⟩ := (p.wrap_spec y).2
  exact (p.sep_shift _ _ i k).symm.trans (by rw [← hi,← hk])

end Orient.Period

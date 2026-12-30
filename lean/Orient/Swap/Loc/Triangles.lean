import Orient.Swap.Loc.StarTest
import Mathlib.Analysis.Convex.Combination

/-! Nearly equilateral triples of separated points meet only in common
faces. Subtract two barycentric representations; the signed second moment
about any vertex is independent of the vertex. Evaluate it on the largest
positive and negative coefficients. -/
noncomputable section
open LJ Set Orient.Concrete
open scoped Classical RealInnerProductSpace
namespace Orient.Swap

variable {s t u : Finset Plane} {l : ℝ} {w : Plane → ℝ}

lemma moment_eq (hw : ∑ x ∈ u, w x = 0) (hw' : ∑ x ∈ u, w x • x = 0) (y : Plane) :
    ∑ x ∈ u, w x * ‖x-y‖^2 = ∑ x ∈ u, w x * ‖x‖^2 := by
  have e : ∑ x ∈ u, w x * ⟪x,y⟫ = 0 := by
    simp only [← real_inner_smul_left,← sum_inner,hw',inner_zero_left]
  simp only [norm_sub_sq_real,mul_add,mul_sub,mul_left_comm (w _) (2:ℝ),
    Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,e,
    ← Finset.sum_mul,hw,zero_mul,mul_zero,sub_zero,add_zero]

def Short (l : ℝ) (s : Finset Plane) :=
  ∀ x ∈ s, ∀ y ∈ s, ‖x-y‖ ≤ 1.01*l

def Distant (l : ℝ) (s : Finset Plane) :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 0.99*l ≤ ‖x-y‖

lemma negative_moment (hl : 0 < l) (cnt : u.card ≤ 6)
    (sep : Distant l u) (b : Short l s)
    (hw : ∑ x ∈ u, w x = 0) (hw' : ∑ x ∈ u, w x • x = 0)
    (pos : ∀ x ∈ u, 0 < w x → x ∈ s) (ne : ∃ x ∈ u, 0 < w x) :
    ∑ x ∈ u, w x*‖x‖^2 < 0 := by
  obtain ⟨z,hz,p⟩ := ne
  obtain ⟨y,hy,large⟩ := Finset.exists_max_image u w ⟨z,hz⟩
  have yp := p.trans_le (large z hz)
  let C := w y * (0.04*l^2)
  have on (x) (hx : x ∈ u) :
      w x * (‖x-y‖^2-(0.99*l)^2) ≤ C - if x = y then w y*(0.99*l)^2 else 0 := by
    by_cases e : x = y
    · subst x
      simp only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
        zero_sub,mul_neg,↓reduceIte]
      have : 0 ≤ C := by unfold C; positivity
      linarith
    rw [ite_eq_right e,sub_zero]
    rcases le_or_gt (w x) 0 with neg|g
    · exact (mul_nonpos_of_nonpos_of_nonneg neg (sub_nonneg.mpr (pow_le_pow_left₀
        (by positivity) (sep _ hx _ hy e) 2))).trans (by unfold C; positivity)
    have d := pow_le_pow_left₀ (norm_nonneg _) (b x (pos x hx g) y (pos y hy yp)) 2
    exact (mul_le_mul_of_nonneg_left (by linarith : ‖x-y‖^2-(0.99*l)^2 ≤ 0.04*l^2)
      g.le).trans (mul_le_mul_of_nonneg_right (large x hx) (by positivity))
  have h := Finset.sum_le_sum on
  simp only [mul_sub,Finset.sum_sub_distrib,moment_eq hw hw' y,← Finset.sum_mul,hw,zero_mul,
    sub_zero,Finset.sum_const,nsmul_eq_mul,Finset.sum_ite_eq',ite_eq_left hy] at h
  have c : (u.card:ℝ) * C ≤ 6*C := mul_le_mul_of_nonneg_right (by exact_mod_cast cnt)
    (by unfold C; positivity)
  unfold C at c h
  linarith [mul_pos yp (sq_pos_of_pos hl)]

lemma hull_meet (hl : 0 < l) (cs : s.card ≤ 3) (ct : t.card ≤ 3)
    (ds : Short l s) (dt : Short l t) (sep : Distant l (s ∪ t)) :
    convexHull ℝ (s : Set Plane) ∩ convexHull ℝ (t : Set Plane) ⊆
      convexHull ℝ ((s : Set Plane) ∩ t) := by
  rintro z ⟨hs,ht⟩
  let V := s ∪ t
  have weights (I : Finset Plane) (hI : I ⊆ V) (h : z ∈ convexHull ℝ (I : Set Plane)) :
      ∃ f : Plane → ℝ, (∀ x, 0 ≤ f x) ∧ (∀ x ∉ I, f x = 0) ∧
        (∑ x ∈ V, f x) = 1 ∧ (∑ x ∈ V, f x • x) = z := by
    obtain ⟨p,hp,u,v⟩ := Finset.mem_convexHull'.mp h
    let f := (I : Set Plane).indicator p
    have off (x) (hx : x ∉ I) : f x = 0 := indicator_of_notMem hx _
    refine ⟨f,fun x => ?_,off,?_,?_⟩
    · by_cases hx : x ∈ I
      · rw [show f x = p x from indicator_of_mem hx _]; exact hp _ hx
      rw [off x hx]
    · rw [← Finset.sum_subset hI (fun x _ hx => off x hx)]
      exact (Finset.sum_congr rfl fun x hx => indicator_of_mem hx p).trans u
    rw [← Finset.sum_subset hI (f := fun x => f x • x)
      (fun x _ hx => by rw [off x hx,zero_smul])]
    exact (Finset.sum_congr rfl fun x hx => by rw [show f x = p x from indicator_of_mem hx _]).trans v
  obtain ⟨f,pf,offf,onef,sumf⟩ := weights s Finset.subset_union_left hs
  obtain ⟨g,pg,offg,oneg,sumg⟩ := weights t Finset.subset_union_right ht
  have le : V.card ≤ 6 := (Finset.card_union_le ..).trans (by omega)
  have zero : (∑ x ∈ V, (f x-g x)) = 0 := by rw [Finset.sum_sub_distrib,onef,oneg,sub_self]
  have pos (x) (_ : x ∈ V) (h : 0 < f x-g x) : x ∈ s := by
    by_contra h'
    linarith [offf x h',pg x]
  have neg (x) (_ : x ∈ V) (h : 0 < g x-f x) : x ∈ t := by
    by_contra h'
    linarith [offg x h',pf x]
  have eq : ∀ x ∈ V, f x = g x := by
    have alt (f g : Plane → ℝ) (ef : ∑ x ∈ V, f x = 1) (eg : ∑ x ∈ V, g x = 1)
        (h : ¬ ∃ x ∈ V, 0 < f x-g x) : ∀ x ∈ V, f x = g x := by
      push Not at h
      exact (Finset.sum_eq_sum_iff_of_le (fun x hx => sub_nonpos.mp (h x hx))).mp
        (ef.trans eg.symm)
    by_cases h : ∃ x ∈ V, 0 < f x-g x
    · by_cases k : ∃ x ∈ V, 0 < g x-f x
      · have a := negative_moment hl le sep ds zero (by
          simp only [sub_smul,Finset.sum_sub_distrib,sumf,sumg,sub_self]) pos h
        have b := negative_moment (w := fun x => g x-f x) hl le sep dt
          (by rw [Finset.sum_sub_distrib,oneg,onef,sub_self])
          (by simp only [sub_smul,Finset.sum_sub_distrib,sumf,sumg,sub_self]) neg k
        simp only [sub_mul,Finset.sum_sub_distrib] at a b
        linarith
      exact fun x hx => (alt g f oneg onef k _ hx).symm
    exact alt f g onef oneg h
  have off (x) (hx : x ∈ V) (h : x ∉ s ∩ t) : f x = 0 := by
    by_cases k : x ∈ s
    · rw [eq x hx,offg x (fun u => h (Finset.mem_inter.mpr ⟨k,u⟩))]
    exact offf x k
  have sub : s ∩ t ⊆ V := Finset.inter_subset_left.trans Finset.subset_union_left
  rw [← Finset.coe_inter]
  exact Finset.mem_convexHull'.mpr ⟨f,fun x _ => pf x,(Finset.sum_subset sub off).trans onef,
    (Finset.sum_subset sub (fun x hx h => by rw [off x hx h,zero_smul])).trans sumf⟩

end Orient.Swap

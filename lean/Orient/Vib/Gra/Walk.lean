import Orient.Vib.Gra.Occupied

/-! Directed free spokes. The reverse of a spoke ending at a pin is
completed by the identity. This makes every continuation by a prescribed
turn a permutation; only walks staying in the free part are used to
evaluate actual displacements. -/
noncomputable section
open LJ LJ.Local Orient.Rigid Finset
open scoped Classical
namespace Orient.Vib

abbrev Spoke (b : Record) := Fin b.free × Fin 6

variable {p : Period} {b : Record} {y : b.Space} {l : ℝ}

namespace Fans
variable (f : Fans b p y l)

def step (e : Spoke b) := (f e.1).v e.2 - p.wrap (y e.1)

def Opposite (e a : Spoke b) :=
  f.step a = -f.step e ∧ ∃ v, (f e.1).v e.2 = p.wrap (y a.1) + p.shift v

lemma symm {e a : Spoke b} (h : f.Opposite e a) : f.Opposite a e := by
  obtain ⟨h,v,hv⟩ := h
  refine ⟨by rw [h,neg_neg],0-v,?_⟩
  rw [show p.shift (0-v) = -p.shift v by
    unfold Period.shift; rw [← triPoint_sub,triPoint_zero,zero_sub,map_neg]]
  unfold step at h
  rw [hv] at h
  linear_combination (norm := abel) h

structure Labels : Prop where
  card : (b.placed p y).card = b.fixed+b.free
  sep : ∀ i j, ∀ v, p.wrap (y i) = p.wrap (y j)+p.shift v → i = j

omit f in
lemma labels {η : ℝ} (pos : 0 < η) (card : (b.placed p y).card = b.fixed+b.free)
    (sep : separated p η (b.placed p y)) : Labels (b := b) (p := p) (y := y) := by
  refine ⟨card,fun i j v hv => ?_⟩
  by_contra ne
  have h := sep _ (placed_mem j) _ (placed_mem i) (by
    intro eq
    have hi : (Sum.inr j : Fin b.fixed ⊕ Fin b.free) = .inr i := labels_injective card eq
    exact ne (Sum.inr.inj hi.symm))
  change η < ⨅ u, ‖p.wrap (y j)-p.wrap (y i)+p.shift u‖ at h
  have w := h.trans_le (ciInf_le (show BddBelow (Set.range fun u =>
    ‖p.wrap (y j)-p.wrap (y i)+p.shift u‖) from
      ⟨0,by rintro _ ⟨_,rfl⟩; exact norm_nonneg _⟩) v)
  rw [hv,show p.wrap (y j)-(p.wrap (y j)+p.shift v)+p.shift v = 0 by abel,norm_zero] at w
  linarith

variable (c : Labels (b := b) (p := p) (y := y))

include c in
lemma unique {e a a' : Spoke b} (h : f.Opposite e a) (k : f.Opposite e a') : a = a' := by
  obtain ⟨h,v,hv⟩ := h
  obtain ⟨k,w,hw⟩ := k
  have eq : a.1 = a'.1 := c.sep _ _ (w-v) (by
    rw [show p.shift (w-v) = p.shift w-p.shift v by
      simp only [Period.shift,← triPoint_sub,map_sub]]
    linear_combination (norm := abel) hw - hv)
  refine Prod.ext eq ?_
  have e' := h.trans k.symm
  unfold step at e'
  rw [eq] at e'
  exact (f a'.1).inj (sub_left_injective e')

def back (e : Spoke b) : Spoke b :=
  if h : ∃ a, f.Opposite e a then h.choose else e

include c in
lemma back_eq {e a : Spoke b} (h : f.Opposite e a) : f.back e = a := by
  have ha : ∃ a, f.Opposite e a := ⟨a,h⟩
  rw [back,dite_eq_left ha]
  exact f.unique c ha.choose_spec h

include c in
lemma involutive : Function.Involutive f.back := by
  intro e
  by_cases ha : ∃ a, f.Opposite e a
  · obtain ⟨a,h⟩ := ha
    rw [f.back_eq c h,f.back_eq c (f.symm h)]
  simp [back,ha]

lemma interior (e : Spoke b) (i : Fin b.free) (v : Lattice)
    (h : (f e.1).v e.2 = p.wrap (y i) + p.shift v) :
    ∃ j, f.Opposite e (i,j) := by
  let z := p.wrap (y e.1)-p.shift v
  have mem : z ∈ lifted b p y := by
    have hx : p.wrap (y e.1) ∈ lifted b p y := by
      simp only [lifted,Period.lift,Set.mem_iUnion,Set.mem_range]
      exact ⟨_,⟨⟨_,placed_mem e.1,rfl⟩,(wrap_spec _ _).1⟩,0,by simp [Period.shift,triPoint_zero]⟩
    exact (lift_shift p _ z v).mp (by simpa [z] using hx)
  have hs := (f e.1).spoke e.2
  have d : z-p.wrap (y i) = -f.step e := by unfold step z; rw [h]; abel
  have hn : near l (p.wrap (y i)) z := by
    refine ⟨sub_ne_zero.mp ?_,?_⟩
    · rw [d,neg_ne_zero]; exact sub_ne_zero.mpr hs.1
    · rw [d,norm_neg]; exact hs.2
  obtain ⟨j,hj⟩ := (f i).covers z mem hn
  exact ⟨j,by change (f i).v j-p.wrap (y i) = _; rw [hj,d],v,h⟩

def continueAt (δ : Fin 6) : Equiv.Perm (Spoke b) :=
  (show Equiv.Perm (Spoke b) from ⟨f.back,f.back,f.involutive c,f.involutive c⟩).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight (3+δ)))

def walk (turns : ℕ → Fin 6) : ℕ → Equiv.Perm (Spoke b)
  | 0 => Equiv.refl _
  | j+1 => (walk turns j).trans (f.continueAt c (turns j))

def alpha (a : Fin b.free → ℝ) (e : Spoke b) :=
  radial (T (eu e.2)) ((f e.1).edge (a e.1) e.2)

def gamma (a : Fin b.free → ℝ) (e : Spoke b) :=
  Local.cross (T (eu e.2)) ((f e.1).edge (a e.1) e.2 - T (eu e.2))

lemma radial_sum (a : Fin b.free → ℝ) : ∑ e, f.alpha a e = radialTotal f a :=
  Fintype.sum_prod_type _

lemma square_sum (a : Fin b.free → ℝ) :
    ∑ e, (f.alpha a e ^ 2 + f.gamma a e ^ 2) = spokeError f a := by
  rw [Fintype.sum_prod_type]
  unfold spokeError
  apply sum_congr rfl
  intro i _
  unfold Fan.frameError
  apply sum_congr rfl
  intro j _
  simp only [alpha,gamma,radial,cross_sq,unit_norm,one_pow,one_mul]
  ring

end Fans
end Orient.Vib

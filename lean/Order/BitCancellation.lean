import Order.ExchangeMasks
import Order.EndWindows
import Order.EndAgreement

noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Swap.Str
open Concrete

variable {r : Run} {j n : ℕ} {p q : Period} {ν : Channel}
  {x y u v : Seam} {both : Bool}

private lemma end_pair_aux (hw : 0 < width (r.a.R j) (n+1))
    (swap : Crossed r j p ν (n+1) both x y u v)
    (i : Lattice) (F : Seam → ℝ)
    (locality : ∀ e ∈ r.seams j p ν, ∀ f ∈ r.seams j p ν,
      (∀ w, endLabel (r.a.R j) i w → seamField r j p ν e w = seamField r j p ν f w) →
        F e = F f) :
    F u + F v = F x + F y := by
  let R := r.a.R j
  have inside {e f g : Seam} (he : e ∈ r.seams j p ν)
      (hf : f ∈ r.seams j p ν) (hg : g ∈ r.seams j p ν)
      (eq : e.field = exchange R (n+1) both f.field g.field)
      (low : 2*rad i < 3*R) : F e = F (if both then f else g) := by
    refine locality _ he _ (by split <;> assumption) fun w m => ?_
    have inner : rad w < 2*R := by rw [endLabel,ite_eq_left low] at m; exact m
    have a := congrFun (exchange_inside (R := R) f.field g.field hw both) w
    simp only [Run.mask,ite_eq_left inner] at a
    simp only [seamField,physical,eq,a]
    cases both <;> rfl
  have outside {e f g : Seam} (he : e ∈ r.seams j p ν)
      (hf : f ∈ r.seams j p ν)
      (eq : e.field = exchange R (n+1) both f.field g.field)
      (high : ¬ 2*rad i < 3*R) : F e = F f := by
    refine locality _ he _ hf fun w m => ?_
    have outer : 9*R ≤ 2*rad w := by rw [endLabel,ite_eq_right high] at m; exact m
    have a := congrFun (exchange_outside f.field g.field R n both) w
    simp only [Run.mask,ite_eq_left outer] at a
    simp only [seamField,physical,eq,a]
  by_cases low : 2*rad i < 3*R
  · rw [inside swap.ha swap.hx swap.hy swap.field₁ low,
      inside swap.hb swap.hy swap.hx swap.field₂ low]
    cases both <;> simp [add_comm]
  exact congrArg₂ (· + ·) (outside (g := y) swap.ha swap.hx swap.field₁ low)
    (outside (g := x) swap.hb swap.hy swap.field₂ low)

lemma end_pair {R : ℕ} (hR : r.a.R j = R) (hw : 0 < width R (n+1))
    (swap : Crossed r j p ν (n+1) both x y u v)
    (i : Lattice) (F : Seam → ℝ)
    (locality : ∀ e ∈ r.seams j p ν, ∀ f ∈ r.seams j p ν,
      (∀ w, endLabel R i w → seamField r j p ν e w = seamField r j p ν f w) →
        F e = F f) :
    F u + F v = F x + F y := by
  subst R
  exact end_pair_aux hw swap i F locality

variable {a : Params} {U : Correction}

lemma bits_pair (c : End.Context a U j p q ν) (br : End.bitRange a j)
    (hw : 0 < width (a.R j) (n+1))
    (swap : Crossed (run a U) j p ν (n+1) both x y u v)
    {i : Lattice} (hi : i ∈ Ring (a.R j) \ midSet (a.R j)) :
    let F := fun e => rootBit (run a U) j p ν e i
    F u + F v = F x + F y := by
  intro F
  refine end_pair (R := a.R j) (r := run a U) (j := j) rfl hw swap i F ?_
  intro e he f hf eq
  have nonneg := (c.η.trans_le c.bounds.1).le
  refine bit_agreement c br (eq i (end_near c he he hi (mem_sdiff.mp hi).1
    (by rw [p.sep_self]; exact nonneg))) ?_
  intro g mg w mw near
  have hg : g ∈ (run a U).seams j p ν := by
    rcases mem_insert.mp mg with rfl|m
    · exact he
    rw [mem_singleton.mp m]
    exact hf
  refine eq _ (end_near c hg hg hi mw ?_)
  rw [p.sep_symm]
  exact (p.sep_le_norm ..).trans near

theorem bit_cancel (c : End.Context a U j p q ν) (rs : RefillScale a)
    (d : a.c ∈ Set.Ioc (0:ℝ) (1/100)) (br : End.bitRange a j)
    (split : (run a U).Split j p q ν)
    (inj : ∀ e ∈ (run a U).seams j p ν,
      Set.InjOn (seamField (run a U) j p ν e) ↑(Ring (a.R j)))
    (hw : 0 < width (a.R j) (n+1))
    (swap : Crossed (run a U) j p ν (n+1) both x y u v) :
    let F := excess (run a U) j p ν
    F u + F v = F x + F y := by
  intro F
  obtain ⟨_,_,_,_,h⟩ := split
  have cost (e) (he : e ∈ (run a U).seams j p ν) :
      F e = ∑ i ∈ Ring (a.R j) \ midSet (a.R j), rootBit (run a U) j p ν e i :=
    middle_bits c rs d br.1 he (inj e he) (h e he).2.2.2.1
  rw [cost _ swap.ha,cost _ swap.hb,cost _ swap.hx,cost _ swap.hy,
    ← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ m => bits_pair c br hw swap m

end Orient.Swap.Str

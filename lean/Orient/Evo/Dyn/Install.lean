import Orient.Evo.Dyn.Reweight

noncomputable section
open LJ LJ.Local MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Evo.Dyn
open Concrete

variable {r : Run} {p : Period} {j n : ℕ}

def Trim (r : Run) (j : ℕ) (p : Period) :=
  ∀ X, r.U (j+1) p X = r.U (j+1) p (keepBits (r.a.topBit j) X)

lemma trim_output (a : Params) (U : Correction) (j : ℕ) (p : Period) : Trim (run a U) j p := by
  intro X
  change trajectory a U (j+1) p X = trajectory a U (j+1) p (keepBits (a.topBit j) X)
  simp only [trajectory,history,Function.update_self,advance,one_ne_zero,↓reduceIte,
    show (frame a (history a U j)).a = a from rfl,trim le_rfl]

lemma chem_succ (hb : 1 < r.a.B) (g : Gates r (j+1)) (hp : r.a.minL (j+1) ≤ p.L)
    {X Y : Cloud} (old : r.sectorOK (j+1) p X)
    (ok : r.sectorOK (j+1) p Y) (eq : keepBits (r.a.topBit j) Y = X)
    (card : X.card = Y.card) : r.chem (j+1) p Y = r.chem j p X - r.exitRate j p X := by
  have e (i) (hi : i < j+1) : r.exitRate i p X = r.exitRate i p Y := by
    have le := (monotone_nat_of_le_succ (top_mono hb)) (show i ≤ j by omega)
    rw [((g p hp X old).1 i hi).2,((g p hp Y ok).1 i hi).2,← eq,trim le]
  rw [Run.chem,Run.chem,card,Finset.sum_range_succ,sub_add_eq_sub_sub,
    Finset.sum_congr (s₁ := Finset.range j) rfl (fun i hi =>
      e i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))),e j (Nat.lt_succ_self _)]

lemma install_factor (s : Schedule r (j+1) p) (tr : Trim r j p) (pr : r.Propagated j)
    (h : r.a.topBit j+1 ≤ r.a.topBit (j+1)+1)
    {x : Fin n → Plane} (hx : Function.Injective x) (m : ∀ i, x i ∈ p.domain)
    (w : Fin n → Word (r.a.topBit j+1))
    (v : Fin n → Block (r.a.topBit j+1) (r.a.topBit (j+1)+1) → Bool) :
    let Y := marks x (words n h (w,v))
    current r j p 1 (marks x w) * ENNReal.ofReal (freshWeight r (j+1) p Y) =
      ENNReal.ofReal (r.W (j+1) p Y) := by
  intro Y
  let X := marks x w
  have g := s.gates _ le_rfl
  have hp := s.minL _ le_rfl
  by_cases sep : separated p r.a.η X
  · have ok : r.sectorOK j p X := marked_sector m w sep
    have ok' : r.sectorOK (j+1) p Y :=
      marked_sector m _ (marked_sep (r := r) hx w _ sep)
    have eq : keepBits (r.a.topBit j) Y = X := bit_prefix h w v
    have a := prefix_prod hx g hp h w v (next_before s.hb ok).1 ok'
    have card : X.card = Y.card := by
      rw [show X = Finset.univ.image (tagged x w) from rfl,
        show Y = Finset.univ.image (tagged x (words n h (w,v))) from rfl,
        Finset.card_image_of_injective _ (tagged_inj hx _),
        Finset.card_image_of_injective _ (tagged_inj hx _)]
    have hard : hardFactor r.a.η p X = hardFactor r.a.η p Y := marked_hard _ _ hx _ _
    have pt : points X = points Y := by simp only [X,Y,marked_points]
    have u : r.U (j+1) p Y = r.U (j+1) p X := (tr Y).trans (by rw [eq])
    have d : r.chem j p X + r.smooth j p X +
        (-1*r.exitRate j p X + r.flow j 1 p X - r.U j p X) =
        r.chem (j+1) p Y + r.smooth (j+1) p Y := by
      rw [chem_succ s.hb g hp (next_before s.hb ok).1 ok' eq card,Run.smooth,Run.smooth,pt,pr.2.1,u]
      ring
    change current r j p 1 X * _ = _
    rw [current,ite_eq_left ok,← ENNReal.ofReal_mul' (fresh_nonneg g hp ok'),Run.W,Run.W,
      hard,show r.bits (j+1) p Y Y = r.bits j p X X * freshWeight r (j+1) p Y from a,
      ← d,Real.exp_add (r.chem j p X + r.smooth j p X)]
    congr 1
    ring
  have ny : ¬separated p r.a.η Y := fun d => sep (marked_sep hx _ w d)
  have bad : ¬r.sectorOK j p X := fun w => sep w.1
  change current r j p 1 X * _ = _
  rw [current,ite_eq_right bad,Run.W,hard_zero s.η ny,mul_zero,zero_mul,zero_mul,
    ENNReal.ofReal_zero]

def liftTest (f : Cloud → ℝ≥0∞) : Test := fun X _ => f X

theorem install_density (s : Schedule r (j+1) p) (tr : Trim r j p) (pr : r.Propagated j)
    (f : Cloud → ℝ≥0∞) :
    integrate (r.a.topBit j+1) p.domain
        (fun X => current r j p 1 X * install r p (j+1) (liftTest f) X 0) =
      integrate (r.a.topBit (j+1)+1) p.domain (fun Y => ENNReal.ofReal (r.W (j+1) p Y) * f Y) := by
  have h := Nat.succ_le_succ (top_mono s.hb j)
  exact integrate_colours p h (fun X => ENNReal.ofReal (freshWeight r (j+1) p X)) f
    (current r j p 1) (fun Y => ENNReal.ofReal (r.W (j+1) p Y))
    fun _ _ hx m => install_factor s tr pr h hx m

end Orient.Evo.Dyn

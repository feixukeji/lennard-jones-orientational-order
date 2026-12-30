import Orient.Rec.Fibre.Tables
import Orient.Rec.Fibre.ChartEvents

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] {S : Ω → Set Plane}
  {r : Run} {j : ℕ} {p : Period} {Q : Cell}

lemma local_sites {C : Ω → Config} (h : Probes (fun u => (C u).val) ι) (p : Period) (Q : Cell) :
    Sites (fun u => localSet p Q (C u).val) := by
  let t := fun (u : Ω) (x : Plane) => Code.gauge p (x-ctr p Q) ≤ 3*p.L/2^Q.1
  exact ⟨fun u => finite_local _ _ _,(h.restrict (P := t) fun _ m =>
    measurableSet_le ((gaugeM p).comp (m.sub measurable_const)) measurable_const).finite _⟩

lemma pred_cong {T : Set Plane} {d : Lattice × ℤ} {v w}
    (e : EqOn v w (localSet p Q T)) (h : predicts r j p Q T d v) : predicts r j p Q T d w := by
  obtain ⟨a,b,f,g,t⟩ := h
  exact ⟨a.congr e,b,fun x hx => by rw [← e hx]; exact f _ hx,
    fun x hx y hy => by rw [← e hx,← e hy]; exact g _ hx _ hy,fun x hx y hy z hz => by
      rw [← e hx,← e hy,← e hz]; exact t _ hx _ hy _ hz⟩

lemma distM {f : Ω → Plane} (m : Measurable f) (r : Run) (j : ℕ) (p : Period) (Q : Cell)
    (c : Lattice) (d : Lattice × ℤ) :
    Measurable (fun u => ‖triPoint 1 c - predict r.a (side (r.a.M j) Q) d
      ((r.spacing j)⁻¹ • (f u-ctr p Q))‖) := by
  unfold predict
  fun_prop

lemma predictsM (h : Sites (fun u => localSet p Q (S u))) (r : Run) (j : ℕ)
    {d : Ω → Lattice × ℤ} (md : Disc d) {v : Ω → Plane → Lattice}
    (mv : ∀ f, Measurable f → Disc fun u => v u (f u)) :
    Event fun u => predicts r j p Q (S u) (d u) (v u) := by
  unfold predicts
  dsimp only
  refine Event.and ?_ ((md.test fun a => |a.2*prec r.a| ≤ 7).and
    (Event.and ?_ (Event.and ?_ ?_)))
  · change Event fun u => ∀ x ∈ localSet p Q (S u), ∀ y ∈ localSet p Q (S u),
      v u x = v u y → x = y
    exact h.all fun x mx => h.all fun y my => ((mv x mx).eq (mv y my)).imp (eqM _ _ mx my)
  · apply h.all
    intro x mx
    exact measurableSet_le (meas_glue.bind (g := fun u a =>
      ‖triPoint 1 a.1 - predict r.a (side (r.a.M j) Q) a.2
        ((r.spacing j)⁻¹ • (x u-ctr p Q))‖)
      ((mv x mx).pair md) (fun a => distM mx r j p Q a.1 a.2)) measurable_const
  · exact h.all fun x mx => h.all fun y my => Event.iff (near_meas mx my _)
      (((mv y my).pair (mv x mx)).test (fun a => hex (a.1-a.2) = 1))
  apply h.all
  intro x mx
  apply h.all
  intro y my
  apply h.all
  intro z mz
  exact Event.imp (near_meas mx my _) (Event.imp (near_meas mx mz _) (Event.imp (near_meas my mz _)
    (Event.imp (measurableSet_lt measurable_const (crossM (my.sub mx) (mz.sub mx)))
      (((mv x mx).pair ((mv y my).pair (mv z mz))).test fun a =>
        0 < Local.cross (triPoint 1 (a.2.1-a.1)) (triPoint 1 (a.2.2-a.1))))))

end Orient.Rec.Fibre

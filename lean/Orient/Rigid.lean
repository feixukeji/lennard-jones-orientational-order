import Orient.Rigid.Disc
import Orient.Rigid.Charts
import Orient.Rigid.Modulus

namespace Orient

theorem rigidity : Rigidity := Rigid.rigidity_of_modulus Rigid.modulus

theorem discFixedPoint : DiscFixedPoint := Rigid.disc

theorem localCharts : LocalCharts := fun _ _ => Rigid.charts

end Orient

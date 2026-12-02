import Frankl.ArcCells.MAll

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem arc_energy_check : Rectangle (fun x y => arcRatio x y ≤ arcEnergyFloor x y)
    (57/100) (139/200) (57/100) (139/200) :=
  (rectangle_join_right (rectangle_join_left (energy_cell (a := (57/100)) (b := (253/400)) (c := (57/100)) (d := (253/400)) (by decide +kernel))
    (rectangle_join_right (rectangle_join_left (energy_cell (a := (253/400)) (b := (531/800)) (c := (57/100)) (d := (481/800)) (by decide +kernel))
    (rectangle_join_right (rectangle_join_left (energy_cell (a := (531/800)) (b := (1087/1600)) (c := (57/100)) (d := (937/1600)) (by decide +kernel))
    (rectangle_join_right (rectangle_join_left (energy_cell (a := (1087/1600)) (b := (2199/3200)) (c := (57/100)) (d := (1849/3200)) (by decide +kernel))
    (rectangle_join_right (energy_cell (a := (2199/3200)) (b := (139/200)) (c := (57/100)) (d := (3673/6400)) (by decide +kernel))
    (energy_cell (a := (2199/3200)) (b := (139/200)) (c := (3673/6400)) (d := (1849/3200)) (by decide +kernel))))
    (rectangle_join_left (energy_cell (a := (1087/1600)) (b := (2199/3200)) (c := (1849/3200)) (d := (937/1600)) (by decide +kernel))
    (energy_cell (a := (2199/3200)) (b := (139/200)) (c := (1849/3200)) (d := (937/1600)) (by decide +kernel)))))
    (rectangle_join_left (energy_cell (a := (531/800)) (b := (1087/1600)) (c := (937/1600)) (d := (481/800)) (by decide +kernel))
    (rectangle_join_right (energy_cell (a := (1087/1600)) (b := (139/200)) (c := (937/1600)) (d := (1899/3200)) (by decide +kernel))
    (energy_cell (a := (1087/1600)) (b := (139/200)) (c := (1899/3200)) (d := (481/800)) (by decide +kernel))))))
    (rectangle_join_left (energy_cell (a := (253/400)) (b := (531/800)) (c := (481/800)) (d := (253/400)) (by decide +kernel))
    (rectangle_join_right (rectangle_join_left (energy_cell (a := (531/800)) (b := (1087/1600)) (c := (481/800)) (d := (987/1600)) (by decide +kernel))
    (rectangle_join_right (energy_cell (a := (1087/1600)) (b := (139/200)) (c := (481/800)) (d := (1949/3200)) (by decide +kernel))
    (energy_cell (a := (1087/1600)) (b := (139/200)) (c := (1949/3200)) (d := (987/1600)) (by decide +kernel))))
    (rectangle_join_left (energy_cell (a := (531/800)) (b := (1087/1600)) (c := (987/1600)) (d := (253/400)) (by decide +kernel))
    (energy_cell (a := (1087/1600)) (b := (139/200)) (c := (987/1600)) (d := (253/400)) (by decide +kernel)))))))
    (rectangle_join_left (rectangle_join_right (energy_cell (a := (57/100)) (b := (253/400)) (c := (253/400)) (d := (531/800)) (by decide +kernel))
    (rectangle_join_left (rectangle_join_right (energy_cell (a := (57/100)) (b := (481/800)) (c := (531/800)) (d := (1087/1600)) (by decide +kernel))
    (rectangle_join_left (rectangle_join_right (energy_cell (a := (57/100)) (b := (937/1600)) (c := (1087/1600)) (d := (2199/3200)) (by decide +kernel))
    (rectangle_join_left (rectangle_join_right (energy_cell (a := (57/100)) (b := (1849/3200)) (c := (2199/3200)) (d := (4423/6400)) (by decide +kernel))
    (energy_cell (a := (57/100)) (b := (1849/3200)) (c := (4423/6400)) (d := (139/200)) (by decide +kernel)))
    (energy_cell (a := (1849/3200)) (b := (937/1600)) (c := (2199/3200)) (d := (139/200)) (by decide +kernel))))
    (rectangle_join_right (energy_cell (a := (937/1600)) (b := (481/800)) (c := (1087/1600)) (d := (2199/3200)) (by decide +kernel))
    (rectangle_join_left (energy_cell (a := (937/1600)) (b := (1899/3200)) (c := (2199/3200)) (d := (139/200)) (by decide +kernel))
    (energy_cell (a := (1899/3200)) (b := (481/800)) (c := (2199/3200)) (d := (139/200)) (by decide +kernel))))))
    (rectangle_join_right (energy_cell (a := (481/800)) (b := (253/400)) (c := (531/800)) (d := (1087/1600)) (by decide +kernel))
    (rectangle_join_left (rectangle_join_right (energy_cell (a := (481/800)) (b := (987/1600)) (c := (1087/1600)) (d := (2199/3200)) (by decide +kernel))
    (energy_cell (a := (481/800)) (b := (987/1600)) (c := (2199/3200)) (d := (139/200)) (by decide +kernel)))
    (energy_cell (a := (987/1600)) (b := (253/400)) (c := (1087/1600)) (d := (139/200)) (by decide +kernel))))))
    (rectangle_join_right (rectangle_join_left (energy_cell (a := (253/400)) (b := (531/800)) (c := (253/400)) (d := (531/800)) (by decide +kernel))
    (rectangle_join_right (energy_cell (a := (531/800)) (b := (139/200)) (c := (253/400)) (d := (1037/1600)) (by decide +kernel))
    (energy_cell (a := (531/800)) (b := (139/200)) (c := (1037/1600)) (d := (531/800)) (by decide +kernel))))
    (rectangle_join_left (rectangle_join_right (energy_cell (a := (253/400)) (b := (531/800)) (c := (531/800)) (d := (1087/1600)) (by decide +kernel))
    (rectangle_join_left (energy_cell (a := (253/400)) (b := (1037/1600)) (c := (1087/1600)) (d := (139/200)) (by decide +kernel))
    (energy_cell (a := (1037/1600)) (b := (531/800)) (c := (1087/1600)) (d := (139/200)) (by decide +kernel))))
    (rectangle_join_right (energy_cell (a := (531/800)) (b := (139/200)) (c := (531/800)) (d := (1087/1600)) (by decide +kernel))
    (rectangle_join_left (energy_cell (a := (531/800)) (b := (1087/1600)) (c := (1087/1600)) (d := (139/200)) (by decide +kernel))
    (energy_cell (a := (1087/1600)) (b := (139/200)) (c := (1087/1600)) (d := (139/200)) (by decide +kernel))))))))

end Frankl.Numerics

import Frankl.TailCells.T57

namespace Frankl.Numerics

theorem TCover : Covers (ScalarTail) (1/65536) (65535/65536) :=
  (cover_join (cover_join (cover_join (cover_join (cover_join TCover5_0
   TCover5_1)
   TCover4_1)
   TCover3_1)
   (cover_join TCover3_2
   (cover_join TCover4_6
   TCover4_7)))
   (cover_join (cover_join (cover_join (cover_join TCover5_16
   TCover5_17)
   (cover_join TCover5_18
   (cover_join TCover6_38
   TCover6_39)))
   (cover_join (cover_join (cover_join (cover_join TCover7_80
   TCover7_81)
   (cover_join TCover7_82
   TCover7_83))
   (cover_join (cover_join TCover7_84
   (cover_join TCover8_170
   TCover8_171))
   (cover_join (cover_join TCover8_172
   TCover8_173)
   (cover_join TCover8_174
   TCover8_175))))
   (cover_join (cover_join (cover_join TCover7_88
   TCover7_89)
   (cover_join TCover7_90
   TCover7_91))
   (cover_join TCover6_46
   TCover6_47))))
   (cover_join (cover_join (cover_join TCover5_24
   TCover5_25)
   TCover4_13)
   (cover_join (cover_join TCover5_28
   (cover_join TCover6_58
   TCover6_59))
   (cover_join (cover_join (cover_join TCover7_120
   TCover7_121)
   (cover_join (cover_join TCover8_244
   TCover8_245)
   (cover_join TCover8_246
   (cover_join TCover9_494
   TCover9_495))))
   (cover_join (cover_join (cover_join (cover_join TCover9_496
   TCover9_497)
   (cover_join TCover9_498
   TCover9_499))
   (cover_join (cover_join TCover9_500
   TCover9_501)
   (cover_join TCover9_502
   TCover9_503)))
   (cover_join (cover_join (cover_join TCover9_504
   TCover9_505)
   TCover8_253)
   (cover_join TCover8_254
   (cover_join TCover9_510
   (cover_join TCover10_1022
   (cover_join TCover11_2046
   TCover11_2047)))))))))))

end Frankl.Numerics

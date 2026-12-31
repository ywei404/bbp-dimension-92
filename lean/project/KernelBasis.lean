import KernelArray
import ShortRows

/-! The thirteen signed blocks in the common grid of length 120. -/
namespace BBP.SmallKernel
open BBP.Transform BBP.Formal94

noncomputable def vec : Fin 13 → Fin 120 → ℚ :=
  ![arr (pack (-4) 4 (num 1)), arr (pack (-8) 6 (num 2)),
    arr (pack (-1024) 20 (num 9)), arr (pack (-1024) 20 (num 10)),
    arr (pack (-1024) 20 (num 11)), arr (pack 4096 24 root3),
    arr (pack 16 8 z8), arr (pack (-1024) 20 zr), arr (pack (-1024) 20 zi),
    arr (pack 4096 24 extra1), arr (pack 4096 24 extra2),
    arr (pack 4096 24 extra3), arr (pack 4096 24 extra4)]

end BBP.SmallKernel

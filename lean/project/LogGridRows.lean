import BBP1415

/-! # The five logarithmic zeros on the three non-dyadic grids -/
namespace BBP.LogGrid
open BBP.SmallKernel BBP.Transform BBP.Mix
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

def y1 : K := ⟨0,0,0,-1/3⟩
def y2 : K := ⟨1/2,0,0,-1/6⟩
def y3 : K := ⟨3/4,0,0,-1/4⟩
def q1 : K := ⟨1/2,1/6,-1/2,1/6⟩
def q2 : K := ⟨1/2,-1/6,-1/2,-1/6⟩

def odd3 : List Atom := [⟨1,radWt (-1),y1⟩,⟨1,radWt 1,y2⟩]
def odd32 : List Atom := [⟨1,radWt (-1),q1⟩,⟨1,radWt 1,q2⟩]

def t3 (j : ℕ) : ℚ := (total odd3 j).a
def t32 (j : ℕ) : ℚ := (total odd32 j).a

theorem odd3_sum : HasSum (term 1 ((3:ℚ)^12) 24 t3) (answer odd3) :=
  log_block (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)
theorem odd32_sum : HasSum (term 1 (((3:ℚ)/2)^12) 24 t32) (answer odd32) :=
  log_block (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

#print axioms odd3_sum
#print axioms odd32_sum
end BBP.LogGrid

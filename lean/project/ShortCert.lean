import ShortLog

namespace BBP.SmallKernel
open BBP.Transform
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000

def Z : K := ⟨1/2,0,1/2,0⟩
def Zsq : K := ⟨0,0,1/2,0⟩
def Zneg5 : K := ⟨1/8,0,1/8,0⟩
def X : K := ⟨1/4,0,0,-1/4⟩
def P : K := ⟨1/4,1/4,1/4,-1/4⟩
def R : K := ⟨1/4,-1/4,1/4,1/4⟩
def imWt (k : ℚ) : K := ⟨0,0,-k,0⟩
def radWt (k : ℚ) : K := ⟨0,0,0,-k⟩

def s8 : List Atom := [⟨1,rat 1,Z⟩,⟨2,rat (-1/2),rat (1/2)⟩]
def sr : List Atom := [⟨2,rat 2,Zsq⟩,⟨5,rat (-1),Zneg5⟩,⟨1,rat 1,Z⟩]
def si : List Atom := [⟨2,imWt 2,Zsq⟩,⟨5,imWt (-1),Zneg5⟩,⟨1,imWt (-1),Z⟩]
def s3 : List Atom := [⟨2,radWt (-6),X⟩]
def ss1 : List Atom := [⟨2,rat 2,X⟩,⟨2,rat (-1),rat (1/2)⟩,⟨2,rat (-1),rat (-1/2)⟩]
def ss2 : List Atom := [⟨1,rat 1,P⟩,⟨1,rat 1,R⟩,⟨2,rat (-1),rat (1/2)⟩]
def ss3 : List Atom := [⟨1,imWt 1,P⟩,⟨1,imWt 1,R⟩]
def ss4 : List Atom := [⟨1,radWt 1,P⟩,⟨1,radWt (-1),R⟩,⟨2,radWt (-2),X⟩]

theorem z8_raw :
    HasSum (term 1 16 8 z8) (answer s8) :=
  log_block (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)
#print axioms z8_raw

theorem zr_raw :
    HasSum (term 1 (-1024) 20 zr) (answer sr) :=
  log_block (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)
#print axioms zr_raw

theorem zi_raw :
    HasSum (term 1 (-1024) 20 zi) (answer si) :=
  log_block (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)
#print axioms zi_raw

theorem root3_raw :
    HasSum (term 1 4096 24 root3) (answer s3) :=
  log_block (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)
#print axioms root3_raw

theorem extra1_raw :
    HasSum (term 1 4096 24 extra1) (answer ss1) :=
  log_block (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)
#print axioms extra1_raw

theorem extra2_raw :
    HasSum (term 1 4096 24 extra2) (answer ss2) :=
  log_block (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)
#print axioms extra2_raw

theorem extra3_raw :
    HasSum (term 1 4096 24 extra3) (answer ss3) :=
  log_block (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)
#print axioms extra3_raw

theorem extra4_raw :
    HasSum (term 1 4096 24 extra4) (answer ss4) :=
  log_block (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)
#print axioms extra4_raw

end BBP.SmallKernel

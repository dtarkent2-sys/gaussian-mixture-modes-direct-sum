module

public import Mathlib
public import Lemmas.Defs
public import Lemmas.Seed2Dk5
public import Lemmas.Seed2Dk5Core
public import Lemmas.Seed2Dk5CentralConc
public import Lemmas.Seed2Dk5CentralGrad

@[expose] public section

set_option autoImplicit false

namespace GmmDirectSum

theorem seed_2d_k5_core : HasCertifiedModes 2 5 20 :=
  k5c_core_of k5_conc1 k5_grad1 k5_conc2 k5_grad2 k5_conc3 k5_grad3

end GmmDirectSum

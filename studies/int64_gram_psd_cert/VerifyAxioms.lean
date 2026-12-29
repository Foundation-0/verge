import Int64GramPsd

-- Every public theorem below must print “does not depend on any axioms”.

-- Arithmetic
#print axioms Gram.addComm
#print axioms Gram.addAssoc
#print axioms Gram.zeroAdd
#print axioms Gram.addNeg
#print axioms Gram.addSwap
#print axioms Gram.negAdd
#print axioms Gram.mulComm
#print axioms Gram.zeroMul
#print axioms Gram.mulOne
#print axioms Gram.negMul
#print axioms Gram.mulNeg
#print axioms Gram.stepMul
#print axioms Gram.mulAdd
#print axioms Gram.addMul
#print axioms Gram.mulAssoc
#print axioms Gram.mulLeftComm
#print axioms Gram.addLeftComm
#print axioms Gram.twice
#print axioms Gram.subCancel
#print axioms Gram.subSelf
#print axioms Gram.subZero
#print axioms Gram.addSub
#print axioms Gram.subNN
#print axioms Gram.leSub
#print axioms Gram.subPos
#print axioms Gram.ltSub
#print axioms Gram.reprNN
#print axioms Gram.reprPos
#print axioms Gram.posNat
#print axioms Gram.nonnegOfPos
#print axioms Gram.neOfPos
#print axioms Gram.addNN
#print axioms Gram.addNP
#print axioms Gram.addPN
#print axioms Gram.mulNN
#print axioms Gram.mulPP
#print axioms Gram.posFactor
#print axioms Gram.sqNN
#print axioms Gram.sqPos
#print axioms Gram.reflLe
#print axioms Gram.lePlus
#print axioms Gram.leChain
#print axioms Gram.plusLe
#print axioms Gram.timesLe
#print axioms Gram.castLe
#print axioms Gram.doubleNN

-- Quadratic
#print axioms Gram.sumStep
#print axioms Gram.sumEq
#print axioms Gram.sumZero
#print axioms Gram.sumAdd
#print axioms Gram.sumMul
#print axioms Gram.sumRight
#print axioms Gram.sumNN
#print axioms Gram.splitFin
#print axioms Gram.sumPos
#print axioms Gram.sumSwap
#print axioms Gram.gramSymmetric
#print axioms Gram.quadTranspose
#print axioms Gram.quadEq
#print axioms Gram.quadAdd
#print axioms Gram.gramSquares
#print axioms Gram.gramPSD

-- Gershgorin
#print axioms Gram.absNN
#print axioms Gram.absNeg
#print axioms Gram.absPos
#print axioms Gram.pairSquare
#print axioms Gram.pairUpper
#print axioms Gram.spike
#print axioms Gram.chargeRow
#print axioms Gram.pairNN
#print axioms Gram.pairedSum
#print axioms Gram.gershgorinPSD
#print axioms Gram.gershgorinPD
#print axioms Gram.liftPSD
#print axioms Gram.liftPD

-- ShiftedCholesky
#print axioms Gram.offNN
#print axioms Gram.obstruction
#print axioms Gram.sumLe
#print axioms Gram.sumBound
#print axioms Gram.negLe
#print axioms Gram.cancelLe
#print axioms Gram.offBound
#print axioms Gram.shiftMargin
#print axioms Gram.homogeneous
#print axioms Gram.restoredMargin
#print axioms Gram.clearDenominator

-- Int64Bounds
#print axioms Gram.leAbs
#print axioms Gram.negLeAbs
#print axioms Gram.absLe
#print axioms Gram.absAdd
#print axioms Gram.absMul
#print axioms Gram.absId
#print axioms Gram.safeOf
#print axioms Gram.safeSub
#print axioms Gram.absSumBound
#print axioms Gram.safeSumOf
#print axioms Gram.overflowSafety
#print axioms Gram.hilbert4
#print axioms Gram.dense16
#print axioms Gram.dense64
#print axioms Gram.doubleDiagonal

-- Sylvester
#print axioms Gram.completeSquare
#print axioms Gram.eliminate
#print axioms Gram.schur2
#print axioms Gram.schur3
#print axioms Gram.bareiss
#print axioms Gram.prodNe
#print axioms Gram.blockPos
#print axioms Gram.axis
#print axioms Gram.pivot2
#print axioms Gram.axis3
#print axioms Gram.pivot3
#print axioms Gram.coords2
#print axioms Gram.coords3
#print axioms Gram.eval2
#print axioms Gram.eval3
#print axioms Gram.sylvester2
#print axioms Gram.sylvester3

-- Witnesses
#print axioms Gram.bothTrue
#print axioms Gram.allFinSound
#print axioms Gram.checkSound
#print axioms Gram.nearPositive
#print axioms Gram.boundary
#print axioms Gram.shifted2
#print axioms Gram.shifted3
#print axioms Gram.shifted4
#print axioms Gram.nullNonzero
#print axioms Gram.singularPSD
#print axioms Gram.negativeRayleigh
#print axioms Gram.unshiftedFailure
#print axioms Gram.asymmetricRejected

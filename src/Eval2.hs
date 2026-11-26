module Eval2
  ( eval
  , Env
  )
where

import           AST
import           Monads
import qualified Data.Map.Strict               as M
import           Data.Maybe
import           Data.Strict.Tuple
import           Control.Monad                  ( liftM
                                                , ap
                                                )

-- Entornos
type Env = M.Map Variable Int

-- Entorno nulo
initEnv :: Env
initEnv = M.empty

-- Mónada estado, con manejo de errores
newtype StateError a =
  StateError { runStateError :: Env -> Either Error ( Pair a Env) }


-- Para calmar al GHC
instance Functor StateError where
  fmap = liftM

instance Applicative StateError where
  pure  = return
  (<*>) = ap

-- Ejercicio 2.a: Dar una instancia de Monad para StateError:
instance Monad StateError where
  return x = StateError (\env -> Right (x :!: env))
  m >>= f = StateError (\env -> case runStateError m env of
                            Left e -> Left e
                            Right (a :!: env') -> runStateError (f a) env')

-- Ejercicio 2.b: Dar una instancia de MonadError para StateError:
instance MonadError StateError where
  throw e = StateError (\_ -> Left e)
  
-- Ejercicio 2.c: Dar una instancia de MonadState para StateError:
instance MonadState StateError where
  lookfor v = StateError (\env -> case M.lookup v env of
                                    Nothing -> Left UndefVar
                                    Just n -> Right (n :!: env))
  update v n = StateError (\env -> Right (() :!: M.insert v n env))

-- Ejercicio 2.d: Implementar el evaluador utilizando la monada StateError.
-- Evalua un programa en el estado nulo
eval :: Comm -> Either Error Env
eval c = case runStateError (stepCommStar c) initEnv of
              Left e -> Left e
              Right (_ :!: env) -> Right env

-- Evalua multiples pasos de un comando, hasta alcanzar un Skip
stepCommStar :: (MonadState m, MonadError m) => Comm -> m ()
stepCommStar Skip = return ()
stepCommStar c    = stepComm c >>= \c' -> stepCommStar c'

-- Evalua un paso de un comando
stepComm :: (MonadState m, MonadError m) => Comm -> m Comm
stepComm Skip = return Skip
stepComm (Let var e) = do e' <- evalExp e
                          update var e'
                          return Skip
stepComm (Seq Skip c2) = return c2
stepComm (Seq c1 c2) = do c1' <- stepComm c1
                          return (Seq c1' c2)
stepComm (IfThenElse b c1 c2) = do b' <- evalExp b
                                   if b' then return c1 else return c2
stepComm (Repeat b c) = return (Seq c (IfThenElse b Skip (Repeat b c)))

-- Evalua una expresion
evalExp :: (MonadState m, MonadError m) => Exp a -> m a
evalExp (Const n) = return n
evalExp (Var v) = lookfor v
evalExp (UMinus e) = do n <- evalExp e
                        return (-n)
evalExp (Plus e1 e2) = do n1 <- evalExp e1
                          n2 <- evalExp e2
                          return (n1 + n2)
evalExp (Minus e1 e2) = do n1 <- evalExp e1
                           n2 <- evalExp e2
                           return (n1 - n2)
evalExp (Times e1 e2) = do n1 <- evalExp e1
                           n2 <- evalExp e2
                           return (n1 * n2)
evalExp (Div e1 e2) = do n1 <- evalExp e1
                         n2 <- evalExp e2
                         if (n2 == 0) then throw DivByZero else return (n1 `div` n2)
evalExp BTrue = return True
evalExp BFalse = return False
evalExp (Lt e1 e2) = do n1 <- evalExp e1
                        n2 <- evalExp e2
                        return (n1 < n2)
evalExp (Gt e1 e2) = do n1 <- evalExp e1
                        n2 <- evalExp e2
                        return (n1 > n2)
evalExp (And e1 e2) = do b1 <- evalExp e1
                         b2 <- evalExp e2
                         return (b1 && b2)          
evalExp (Or e1 e2) = do b1 <- evalExp e1
                        b2 <- evalExp e2
                        return (b1 || b2)    
evalExp (Not e) = do b <- evalExp e
                     return (not b)             
evalExp (Eq e1 e2) = do n1 <- evalExp e1
                        n2 <- evalExp e2
                        return (n1 == n2)  
evalExp (NEq e1 e2) = do n1 <- evalExp e1
                         n2 <- evalExp e2
                         return (n1 /= n2) 
evalExp (EAssgn v e) = do n <- evalExp e
                          update v n
                          return n    
evalExp (ESeq e1 e2) = do _ <- evalExp e1
                          evalExp e2                     
                          